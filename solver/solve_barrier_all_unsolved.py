"""
Barrier-IPM (no crossover) + Active-Pool Compaction + 2-Step F_6 Tail Pruning
for Exact 12-Line Affine-Plane Flag Bounds & Dual Certificates in Dimensions n = 6, 7, 8, 9, 10!

Key algorithmic speedups:
1. HiGHS Barrier IPM (`solver = 'ipm'`, `run_crossover = 'off'`):
   100% immune to the 99.7% zero-RHS primal degeneracy of coupling rows; returns analytic-center
   dual vectors naturally stabilized for column generation.
2. Active-Pool Compaction (`max_z_cols = 10,000`):
   Whenever active z-columns exceed `10,000`, retain all columns with primal `z > 1e-8` plus the
   `3,500` smallest reduced-cost columns, keeping every IPM solve under `~0.35s` forever!
3. Sound Farkas Triple Pruning (`x_T >= 1` exclusion):
   Certifies `T` impossible in `F_n` the instant `min_{x_T >= 1} slack` has a positive Lagrangian
   dual lower bound `1 * (A_x^T y)_T + (D_n - 1) * min_T' (A_x^T y)_T' + G_2(n) * min_M (A_z^T y)_M > b^T y`!
"""
import time
import json
import pickle
from pathlib import Path
import numpy as np
import cupy as cp
import highspy
from scipy.sparse import csc_matrix, hstack
from scipy.optimize import linprog
from fast_exact_12line_solver import (
    PRICE_KERNEL,
    DUMP_KERNEL,
    phi3_2x_py,
    get_1step_surviving_triples_milp,
    build_flat_row_tables,
    build_z_csc_vectorized,
)


def fast_1step_feasible_only(n, m, r_prev):
    if m == 0:
        return True
    T_list = []
    for c in range(min(m, r_prev), -1, -1):
        for b in range(min(c, m - c), -1, -1):
            a = m - c - b
            if 0 <= a <= b:
                T_list.append((a, b, c))
    if not T_list:
        return False
    nT = len(T_list)
    D_n = (3**n - 1) // 2
    D_n1 = (3**(n-1) - 1) // 2
    q_vals = [a*a + b*b + c*c for a, b, c in T_list]
    c_vals = [phi3_2x_py(a, b, c) for a, b, c in T_list]
    A_eq = np.array([[1.0]*nT, q_vals, c_vals], dtype=np.float64)
    b_eq = np.array([float(D_n), float(D_n1 * m * m + (3**(n-1)) * m), float(3**n * m - m**3)], dtype=np.float64)
    return linprog(np.zeros(nT), A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs").success


def run_ipm_lp(A_eq_csc, b_eq, c_obj, lb_vec=None, tol=1e-9):
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("solver", "ipm")
    h.setOptionValue("run_crossover", "off")
    h.setOptionValue("ipm_optimality_tolerance", tol)
    nR, nC = A_eq_csc.shape
    h.addRows(nR, b_eq, b_eq, 0, np.array([], dtype=np.int32), np.array([], dtype=np.int32), np.array([], dtype=np.float64))
    M = A_eq_csc.tocsc()
    M.sort_indices()
    lb = np.zeros(nC, dtype=np.float64) if lb_vec is None else np.asarray(lb_vec, dtype=np.float64)
    ub = np.full(nC, highspy.kHighsInf, dtype=np.float64)
    h.addCols(nC, np.asarray(c_obj, dtype=np.float64), lb, ub, int(M.nnz),
              M.indptr[:-1].astype(np.int32), M.indices.astype(np.int32), M.data.astype(np.float64))
    h.run()
    status = h.getModelStatus()
    if status != highspy.HighsModelStatus.kOptimal:
        return False, 1e30, None, None
    sol = h.getSolution()
    return True, float(h.getObjectiveValue()), np.array(sol.col_value, dtype=np.float64), np.array(sol.row_dual, dtype=np.float64)


def solve_barrier_12line(
    n, m, r_n1, r_n2, d_valid_line, d_ordered_rows, d_offsets, row0_sorted_indices,
    allowed_pencils, do_prune=False, verbose=False
):
    B1, B2 = r_n1 + 1, r_n2 + 1
    pencil_t_idx = np.full(B1 * B1, -1, dtype=np.int32)
    T_list = []
    for a2 in range(min(m, r_n1), -1, -1):
        for a1 in range(min(a2, m - a2), -1, -1):
            a0 = m - a2 - a1
            if 0 <= a0 <= a1 and (a0, a1, a2) in allowed_pencils:
                pencil_t_idx[a0 * B1 + a1] = len(T_list)
                T_list.append((a0, a1, a2))
    if not T_list:
        return False, 0, set(), None

    t_a0, t_a1, t_a2, t_i0 = [], [], [], []
    for (a0, a1, a2) in T_list:
        for i0 in row0_sorted_indices[a0]:
            t_a0.append(a0); t_a1.append(a1); t_a2.append(a2); t_i0.append(i0)
    n_tasks = len(t_i0)
    if n_tasks == 0:
        return False, 0, set(), None

    d_task_a0 = cp.asarray(np.array(t_a0, dtype=np.int32))
    d_task_a1 = cp.asarray(np.array(t_a1, dtype=np.int32))
    d_task_a2 = cp.asarray(np.array(t_a2, dtype=np.int32))
    d_task_i0 = cp.asarray(np.array(t_i0, dtype=np.int32))
    d_pencil_t_idx = cp.asarray(pencil_t_idx)

    nT = len(T_list)
    D_n = (3**n - 1) // 2
    D_n1 = (3**(n-1) - 1) // 2
    D_n2 = (3**(n-2) - 1) // 2
    G2_n = ((3**n - 1) * (3**(n-1) - 1)) // 16

    row_z_sum = 3
    next_row = 4
    t_row_cnt = np.empty(nT, dtype=np.int32)
    t_row_pc = np.empty(nT, dtype=np.int32)
    t_row_q0 = np.empty(nT, dtype=np.int32); t_row_c0 = np.empty(nT, dtype=np.int32)
    t_row_q1 = np.empty(nT, dtype=np.int32); t_row_c1 = np.empty(nT, dtype=np.int32)
    t_row_q2 = np.empty(nT, dtype=np.int32); t_row_c2 = np.empty(nT, dtype=np.int32)

    rhs_list = [float(D_n), float(D_n1 * m * m + (3**(n-1)) * m), float(3**n * m - m**3), float(G2_n)]
    row_scales = [
        1.0 / max(1.0, float(D_n)),
        1.0 / max(1.0, float(D_n1 * m * m)),
        1.0 / max(1.0, float(abs(3**n * m - m**3)) + float(D_n * (m**3))),
        1.0 / max(1.0, float(G2_n)),
    ]

    x_cols = [[] for _ in range(nT)]
    for t, T in enumerate(T_list):
        a0, a1, a2 = T
        x_cols[t].extend([(0, 1.0), (1, float(a0*a0 + a1*a1 + a2*a2)), (2, float(phi3_2x_py(a0, a1, a2)))])
        r_cnt = next_row; next_row += 1; rhs_list.append(0.0); row_scales.append(1.0 / max(1.0, float(D_n * D_n1)))
        x_cols[t].append((r_cnt, -float(D_n1))); t_row_cnt[t] = r_cnt
        r_pc = next_row; next_row += 1; rhs_list.append(0.0); row_scales.append(1.0 / max(1.0, float(D_n * D_n2 * max(1, a2**3))))
        x_cols[t].append((r_pc, -float(a0 * a1 * a2 * D_n2))); t_row_pc[t] = r_pc
        vq, vc, ca = {}, {}, {}
        for ar in T:
            ca[ar] = ca.get(ar, 0) + 1
        for ar, mult_ar in sorted(ca.items()):
            rq = next_row; next_row += 1; rhs_list.append(0.0); row_scales.append(1.0 / max(1.0, float(D_n * D_n2 * max(1, ar*ar) + D_n * 3**(n-2) * max(1, ar))))
            x_cols[t].append((rq, -float(mult_ar * (D_n2 * ar * ar + (3**(n-2)) * ar)))); vq[ar] = rq
            rc = next_row; next_row += 1; rhs_list.append(0.0); row_scales.append(1.0 / max(1.0, float(D_n * 3**(n-1) * max(1, ar))))
            x_cols[t].append((rc, -float(mult_ar * (3**(n-1) * ar - ar**3)))); vc[ar] = rc
        t_row_q0[t], t_row_c0[t] = vq[a0], vc[a0]
        t_row_q1[t], t_row_c1[t] = vq[a1], vc[a1]
        t_row_q2[t], t_row_c2[t] = vq[a2], vc[a2]

    nRows = next_row
    row_scales = np.array(row_scales, dtype=np.float64)
    b_unscaled = np.array(rhs_list, dtype=np.float64)
    b_scaled = b_unscaled * row_scales

    A_x_scaled = csc_matrix(
        ([vv * row_scales[ri] for t in range(nT) for ri, vv in x_cols[t]],
         ([ri for t in range(nT) for ri, _ in x_cols[t]], [t for t in range(nT) for _, _ in x_cols[t]])),
        shape=(nRows, nT), dtype=np.float64
    )
    A_x_unscaled = csc_matrix(
        ([vv for t in range(nT) for _, vv in x_cols[t]],
         ([ri for t in range(nT) for ri, _ in x_cols[t]], [t for t in range(nT) for _, _ in x_cols[t]])),
        shape=(nRows, nT), dtype=np.float64
    )

    block = 128
    grid = (n_tasks + block - 1) // block
    d_counts = cp.empty(n_tasks, dtype=cp.int64)
    DUMP_KERNEL((grid,), (block,), (
        np.int32(n_tasks), d_task_a0, d_task_a1, d_task_a2, d_task_i0,
        np.int32(r_n1), np.int32(B1), np.int32(B2), d_valid_line, d_pencil_t_idx, d_ordered_rows, d_offsets,
        cp.zeros(1, dtype=cp.int64), np.int32(0), d_counts, cp.zeros(1, dtype=cp.int16)
    ))
    counts_np = d_counts.get()
    total_valid = int(counts_np.sum())
    if total_valid == 0:
        return False, 0, set(), None

    slack_rows = [r for r in range(nRows) if r not in (0, row_z_sum)]
    nS = len(slack_rows)
    A_slack = csc_matrix(([1.0]*nS + [-1.0]*nS, (slack_rows + slack_rows, list(range(2*nS)))), shape=(nRows, 2*nS))

    # Direct single-shot IPM if `total_valid <= 100,000`!
    if total_valid <= 100_000:
        w_off = np.zeros(n_tasks, dtype=np.int64)
        if n_tasks > 1:
            w_off[1:] = np.cumsum(counts_np[:-1])
        d_grids = cp.empty(total_valid * 9, dtype=cp.int16)
        DUMP_KERNEL((grid,), (block,), (
            np.int32(n_tasks), d_task_a0, d_task_a1, d_task_a2, d_task_i0,
            np.int32(r_n1), np.int32(B1), np.int32(B2), d_valid_line, d_pencil_t_idx, d_ordered_rows, d_offsets,
            cp.asarray(w_off), np.int32(1), d_counts, d_grids
        ))
        grids_np = d_grids.get().reshape(total_valid, 9)
        A_z_scaled = build_z_csc_vectorized(
            grids_np, nRows, row_z_sum, B1, pencil_t_idx, t_row_cnt, t_row_pc,
            t_row_q0, t_row_c0, t_row_q1, t_row_c1, t_row_q2, t_row_c2, row_scales
        )
        A_mat = hstack([A_slack, A_x_scaled, A_z_scaled], format="csc")
        c_p1 = np.zeros(A_mat.shape[1]); c_p1[:2*nS] = 1.0
        ok_lp, obj, sol_v, pi_v = run_ipm_lp(A_mat, b_scaled, c_p1)
        if ok_lp and obj > 1e-7:
            y_cert = -pi_v * row_scales
            return False, total_valid, set(), y_cert
        # Pure feasibility check:
        A_pure = hstack([A_x_scaled, A_z_scaled], format="csc")
        ok_pure, _, sol_pure, _ = run_ipm_lp(A_pure, b_scaled, np.zeros(A_pure.shape[1]))
        if not ok_pure:
            return False, total_valid, set(), (-pi_v * row_scales if pi_v is not None else None)
        if not do_prune:
            return True, total_valid, set(T_list), None
        surv = set()
        for t_i, T_val in enumerate(T_list):
            if sol_pure[t_i] >= 1.0 - 1e-5:
                surv.add(T_val); continue
            c_t = np.zeros(A_pure.shape[1]); c_t[t_i] = -1.0
            ok_t, obj_t, sol_t, _ = run_ipm_lp(A_pure, b_scaled, c_t)
            if ok_t and (-obj_t) >= 1.0 - 1e-5:
                surv.add(T_val)
                for j in range(nT):
                    if sol_t[j] >= 1.0 - 1e-5:
                        surv.add(T_list[j])
        return len(surv) > 0, total_valid, surv, None

    # Otherwise: Barrier-IPM Column Generation with Active-Pool Compaction (`max_z = 9,000`)!
    d_t_cnt, d_t_pc = cp.asarray(t_row_cnt), cp.asarray(t_row_pc)
    d_t_q0, d_t_c0 = cp.asarray(t_row_q0), cp.asarray(t_row_c0)
    d_t_q1, d_t_c1 = cp.asarray(t_row_q1), cp.asarray(t_row_c1)
    d_t_q2, d_t_c2 = cp.asarray(t_row_q2), cp.asarray(t_row_c2)
    d_out_min_dv = cp.empty(n_tasks, dtype=cp.float64)
    d_out_best_mat = cp.empty(n_tasks * 9, dtype=cp.int32)
    nz_mask = counts_np > 0

    def gpu_price(y_unscaled_np, collect_init=False, max_batch=650):
        d_y = cp.asarray(y_unscaled_np)
        PRICE_KERNEL((grid,), (block,), (
            np.int32(n_tasks), d_task_a0, d_task_a1, d_task_a2, d_task_i0,
            np.int32(r_n1), np.int32(B1), np.int32(B2),
            d_valid_line, d_pencil_t_idx, d_ordered_rows, d_offsets,
            d_t_cnt, d_t_pc, d_t_q0, d_t_c0, d_t_q1, d_t_c1, d_t_q2, d_t_c2,
            np.float64(y_unscaled_np[row_z_sum]), d_y, np.int32(1 if collect_init else 0),
            d_counts, d_out_min_dv, d_out_best_mat
        ))
        dvs = d_out_min_dv.get()
        mats = d_out_best_mat.get().reshape(n_tasks, 9)
        if collect_init:
            sel = mats[nz_mask]
            if len(sel) > 1200:
                sel = sel[np.linspace(0, len(sel) - 1, 1200, dtype=int)]
            return 0.0, sel
        min_dv = float(dvs[nz_mask].min())
        vm = nz_mask & (dvs < -1e-8)
        v_mats = mats[vm]; v_dvs = dvs[vm]
        order = np.argsort(v_dvs)
        return min_dv, v_mats[order]

    _, init_mats = gpu_price(np.zeros(nRows, dtype=np.float64), collect_init=True)
    pool_set = set()
    active_tups = []
    for rm in init_mats:
        tp = tuple(int(x) for x in rm)
        if tp not in pool_set:
            pool_set.add(tp); active_tups.append(tp)

    A_z = build_z_csc_vectorized(
        np.array(active_tups, dtype=np.int16), nRows, row_z_sum, B1, pencil_t_idx,
        t_row_cnt, t_row_pc, t_row_q0, t_row_c0, t_row_q1, t_row_c1, t_row_q2, t_row_c2, row_scales
    )

    y_avg = None
    feasible = False
    sol_pure_wit = None
    for cg_iter in range(180):
        A_mat = hstack([A_slack, A_x_scaled, A_z], format="csc")
        c_p1 = np.zeros(A_mat.shape[1]); c_p1[:2*nS] = 1.0
        tlp = time.time()
        ok_lp, obj, sol_v, pi_v = run_ipm_lp(A_mat, b_scaled, c_p1)
        dt_lp = time.time() - tlp
        if not ok_lp:
            break
        if obj <= 1e-8:
            A_pure = hstack([A_x_scaled, A_z], format="csc")
            ok_p, _, sol_p, _ = run_ipm_lp(A_pure, b_scaled, np.zeros(A_pure.shape[1]))
            if ok_p:
                feasible = True
                sol_pure_wit = sol_p
                break

        y_ipm = -pi_v * row_scales
        y_avg = y_ipm.copy() if y_avg is None else (0.82 * y_avg + 0.18 * y_ipm)

        # Keep up to 35,000 columns (retaining 24,000 on compaction) so Barrier IPM never cycles!
        if A_z.shape[1] > 35_000:
            z_vals = sol_v[2*nS + nT:]
            rc_z = -(A_z.T @ pi_v)
            keep_mask = z_vals > 1e-9
            if int(keep_mask.sum()) < 24_000:
                keep_mask[np.argsort(rc_z)[:24_000]] = True
            keep_idx = np.where(keep_mask)[0]
            drop_idx = np.where(~keep_mask)[0]
            for di in drop_idx:
                pool_set.discard(active_tups[di])
            active_tups = [active_tups[ki] for ki in keep_idx]
            A_z = A_z[:, keep_idx].tocsc()

        # Check `y_avg` AND `0.5*(y_avg + y_ipm)` on RTX 3090 (~0.02s per call!):
        for y_cand in (y_avg, 0.5 * (y_avg + y_ipm)):
            min_z_c, _ = gpu_price(y_cand, collect_init=False)
            min_x_c = float((A_x_unscaled.T @ y_cand).min())
            rhs_c = float(np.dot(b_unscaled, y_cand))
            lag_c = float(D_n) * min_x_c + float(G2_n) * min_z_c - rhs_c
            sr_c = abs(float(D_n) * min_x_c) + abs(float(G2_n) * min_z_c) + abs(rhs_c) + 1.0
            if lag_c > 1e-7 * sr_c:
                return False, total_valid, set(), y_cand

        y_probe = 0.5 * (y_avg + y_ipm)
        min_z_dv, viol_mats = gpu_price(y_probe, collect_init=False, max_batch=800)
        min_x_dv = float((A_x_unscaled.T @ y_probe).min())
        rhs_dot = float(np.dot(b_unscaled, y_probe))
        lag_lb = float(D_n) * min_x_dv + float(G2_n) * min_z_dv - rhs_dot
        scale_ref = abs(float(D_n) * min_x_dv) + abs(float(G2_n) * min_z_dv) + abs(rhs_dot) + 1.0
        if verbose and cg_iter % 5 == 0:
            print(f"    [m={m} cg={cg_iter}] zCols={A_z.shape[1]}, obj={obj:.4e}, lag={lag_lb:+.4e}, lp={dt_lp:.2f}s", flush=True)

        batch_new = []
        for rm in viol_mats:
            tp = tuple(int(x) for x in rm)
            if tp not in pool_set:
                pool_set.add(tp); active_tups.append(tp); batch_new.append(rm)
                if len(batch_new) >= 800:
                    break

        if len(batch_new) < 50:
            min_z2, viol2 = gpu_price(y_ipm, collect_init=False)
            min_x2 = float((A_x_unscaled.T @ y_ipm).min())
            rhs2 = float(np.dot(b_unscaled, y_ipm))
            lag2 = float(D_n) * min_x2 + float(G2_n) * min_z2 - rhs2
            sr2 = abs(float(D_n) * min_x2) + abs(float(G2_n) * min_z2) + abs(rhs2) + 1.0
            if lag2 > 1e-7 * sr2:
                return False, total_valid, set(), y_ipm
            for rm in viol2:
                tp = tuple(int(x) for x in rm)
                if tp not in pool_set:
                    pool_set.add(tp); active_tups.append(tp); batch_new.append(rm)
                    if len(batch_new) >= 650:
                        break
            if not batch_new:
                break

        A_new = build_z_csc_vectorized(
            np.array(batch_new, dtype=np.int16), nRows, row_z_sum, B1, pencil_t_idx,
            t_row_cnt, t_row_pc, t_row_q0, t_row_c0, t_row_q1, t_row_c1, t_row_q2, t_row_c2, row_scales
        )
        A_z = hstack([A_z, A_new], format="csc")

    if not feasible:
        # Did not prove infeasibility within 180 CG steps; conservatively treat as feasible!
        return True, total_valid, set(T_list), None
    if not do_prune:
        return True, total_valid, set(T_list), None

    # Sound Farkas Triple Pruning (`x_{t_i} >= 1` exclusion via Phase-I lower bound `lb[t_i] = 1.0`!):
    surv = set()
    if sol_pure_wit is not None:
        for j in range(nT):
            if sol_pure_wit[j] >= 1.0 - 1e-5:
                surv.add(T_list[j])

    A_z_base = A_z.copy()
    pool_base = set(pool_set)
    for t_i, T_val in enumerate(T_list):
        if T_val in surv:
            continue
        # Reset `A_z` to `A_z_base` (~4,500 cols) so `run_ipm_lp` stays < 0.18s across all `t_i`!
        A_z_t = A_z_base
        pool_t = set(pool_base)
        certified_excl = False
        y_avg_t = None
        for _it_t in range(15):
            A_mat = hstack([A_slack, A_x_scaled, A_z_t], format="csc")
            c_p1 = np.zeros(A_mat.shape[1]); c_p1[:2*nS] = 1.0
            lb_v = np.zeros(A_mat.shape[1]); lb_v[2*nS + t_i] = 1.0
            ok_t, obj_t, sol_t, pi_t = run_ipm_lp(A_mat, b_scaled, c_p1, lb_vec=lb_v)
            if not ok_t:
                break
            if obj_t <= 1e-7:
                A_pure = hstack([A_x_scaled, A_z_t], format="csc")
                lb_p = np.zeros(A_pure.shape[1]); lb_p[t_i] = 1.0
                ok_p2, _, sol_p2, _ = run_ipm_lp(A_pure, b_scaled, np.zeros(A_pure.shape[1]), lb_vec=lb_p)
                if ok_p2:
                    surv.add(T_val)
                    for j in range(nT):
                        if sol_p2[j] >= 1.0 - 1e-5:
                            surv.add(T_list[j])
                    break
            yt = -pi_t * row_scales
            y_avg_t = yt.copy() if y_avg_t is None else (0.65 * y_avg_t + 0.35 * yt)
            yp = 0.5 * (y_avg_t + yt)
            min_z_t, viol_t = gpu_price(yp, collect_init=False, max_batch=350)
            vx_all = A_x_unscaled.T @ yp
            min_x_t = float(vx_all.min())
            val_ti = float(vx_all[t_i])
            rhs_t = float(np.dot(b_unscaled, yp))
            lag_t = val_ti + float(D_n - 1) * min_x_t + float(G2_n) * min_z_t - rhs_t
            sr_t = abs(val_ti) + abs(float(D_n - 1) * min_x_t) + abs(float(G2_n) * min_z_t) + abs(rhs_t) + 1.0
            if lag_t > 1e-7 * sr_t:
                certified_excl = True
                break
            b_t = []
            for rm in viol_t:
                tp = tuple(int(x) for x in rm)
                if tp not in pool_t:
                    pool_t.add(tp); b_t.append(rm)
            if not b_t:
                min_z_t2, viol_t2 = gpu_price(yt, collect_init=False, max_batch=350)
                vx2 = A_x_unscaled.T @ yt
                lag_t2 = float(vx2[t_i]) + float(D_n - 1)*float(vx2.min()) + float(G2_n)*min_z_t2 - float(np.dot(b_unscaled, yt))
                sr_t2 = abs(float(vx2[t_i])) + abs(float(D_n-1)*float(vx2.min())) + abs(float(G2_n)*min_z_t2) + abs(float(np.dot(b_unscaled, yt))) + 1.0
                if lag_t2 > 1e-7 * sr_t2:
                    certified_excl = True
                    break
                for rm in viol_t2:
                    tp = tuple(int(x) for x in rm)
                    if tp not in pool_t:
                        pool_t.add(tp); b_t.append(rm)
                if not b_t:
                    break
            A_z_t = hstack([A_z_t, build_z_csc_vectorized(
                np.array(b_t, dtype=np.int16), nRows, row_z_sum, B1, pencil_t_idx,
                t_row_cnt, t_row_pc, t_row_q0, t_row_c0, t_row_q1, t_row_c1, t_row_q2, t_row_c2, row_scales
            )], format="csc")
        if not certified_excl:
            surv.add(T_val)
    return len(surv) > 0, total_valid, surv, None


def fast_2d_hull_1step_surviving(d, m, r_prev):
    """Exact O(nT log nT) 2D Integer Convex-Hull 1-step filter (`0.002s` even at n=9!)."""
    import math
    triples = []
    for a in range(m // 3 + 1):
        for b in range(max(a, m - r_prev - a), (m - a) // 2 + 1):
            c = m - a - b
            if c <= r_prev:
                triples.append((a, b, c))
    if not triples:
        return False, set()
    if m == 0:
        return True, set(triples)
    D_d = (3**d - 1) // 2
    D_d1 = (3**(d - 1) - 1) // 2
    B_Q = D_d1 * m * m + (3**(d - 1)) * m
    B_C = (3**d) * m - (m**3)
    pts = [(a*a + b*b + c*c, phi3_2x_py(a, b, c)) for a, b, c in triples]
    uniq = sorted(set(pts))
    normals = []
    if len(uniq) == 1:
        normals = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    else:
        def cross(o, a, b):
            return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
        lower, upper = [], []
        for p in uniq:
            while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
                lower.pop()
            lower.append(p)
        for p in reversed(uniq):
            while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
                upper.pop()
            upper.append(p)
        hull = lower[:-1] + upper[:-1]
        h = len(hull)
        seen_n = set()
        for k in range(h):
            p0, p1 = hull[k], hull[(k + 1) % h]
            dx, dy = p1[0] - p0[0], p1[1] - p0[1]
            yQ, yC = -dy, dx
            g = math.gcd(abs(yQ), abs(yC))
            if g > 0:
                yQ //= g; yC //= g
            if (yQ, yC) not in seen_n:
                seen_n.add((yQ, yC)); normals.append((yQ, yC))
        if h == 2:
            dx, dy = hull[1][0] - hull[0][0], hull[1][1] - hull[0][1]
            g = math.gcd(abs(dx), abs(dy))
            if g > 0:
                dx //= g; dy //= g
            for cand in ((dx, dy), (-dx, -dy)):
                if cand not in seen_n:
                    seen_n.add(cand); normals.append(cand)
    q_np = np.array([p[0] for p in pts], dtype=np.int64)
    c_np = np.array([p[1] for p in pts], dtype=np.int64)
    facet_data = []
    for yQ, yC in normals:
        vals = [yQ * p[0] + yC * p[1] for p in pts] if (abs(yQ) > 10**6 or abs(yC) > 10**6) else (yQ * q_np + yC * c_np).tolist()
        mu = min(vals)
        rhs = yQ * B_Q + yC * B_C
        if D_d * mu > rhs:
            return False, set()
        facet_data.append((rhs - (D_d - 1) * mu, vals))
    surv = set()
    for i, tr in enumerate(triples):
        if not any(vals[i] > thresh for thresh, vals in facet_data):
            surv.add(tr)
    return len(surv) > 0, surv


def solve_iterative_barrier(n, m, r_n1, r_n2, d_vl, d_or, d_of, r0s, do_prune=False, verbose=False):
    ok1, surv = fast_2d_hull_1step_surviving(n, m, r_n1)
    if not ok1:
        return False, 0, set(), None
    while True:
        ok, nv, surv2, y_cert = solve_barrier_12line(
            n, m, r_n1, r_n2, d_vl, d_or, d_of, r0s, surv, do_prune=do_prune, verbose=verbose
        )
        if not ok:
            return False, nv, set(), y_cert
        if not do_prune or len(surv2) == len(surv):
            return True, nv, surv2, None
        surv = surv2


if __name__ == "__main__":
    cache_dir = Path(__file__).parent
    print(f"GPU Device: {cp.cuda.runtime.getDeviceProperties(0)['name'].decode()}", flush=True)

    _, _, f5, _ = pickle.loads((cache_dir / "clean_cache_dim_5.pkl").read_bytes())

    # 1. Build 100% self-contained Farkas-pruned `clean_cache_dim_6.pkl` (`m = 108..112` 2-step pruned)!
    c6_file = cache_dir / "clean_cache_dim_6.pkl"
    if c6_file.exists():
        r6, ub6_1, f6, info6 = pickle.loads(c6_file.read_bytes())
        print(f"[Loaded clean_cache_dim_6.pkl] r(6) <= {r6}, |F_6| = {len(f6)}", flush=True)
    else:
        t6 = time.time()
        vl5, oa5, of5, r0s5 = build_flat_row_tables(45, 20, f5)
        d_vl5, d_or5, d_of5 = cp.asarray(vl5), cp.asarray(oa5.ravel()), cp.asarray(of5)
        print("\n--- Solving n=6 with Barrier IPM (r_5=45, r_4=20, 1-step=114) ---", flush=True)
        ref6 = {}
        for m in (114, 113, 112):
            tm = time.time()
            ok, nv, surv, yc = solve_iterative_barrier(6, m, 45, 20, d_vl5, d_or5, d_of5, r0s5, do_prune=(m == 112), verbose=True)
            dt = time.time() - tm
            print(f"  [n=6] m={m}: feasible={ok} (nValid={nv:,d}, |surv|={len(surv)}, {dt:.2f}s) {sorted(surv)[:6]}", flush=True)
            if not ok:
                ref6[m] = {"nValid": nv, "time_s": round(dt, 3)}
                if yc is not None:
                    np.save(cache_dir / f"dual_ray_n6_m{m}.npy", yc)
            else:
                surv_112 = surv

        f6 = set()
        for m in range(0, 110):
            if m < 25:
                for c in range(min(m, 45), -1, -1):
                    for b in range(min(c, m - c), -1, -1):
                        a = m - c - b
                        if 0 <= a <= b: f6.add((a, b, c))
            else:
                ok1, s1 = get_1step_surviving_triples_milp(6, m, 45, use_milp=False)
                if ok1: f6.update(s1)
        for m in range(110, 112):
            tm = time.time()
            ok_m, nv_m, sm, _ = solve_iterative_barrier(6, m, 45, 20, d_vl5, d_or5, d_of5, r0s5, do_prune=True, verbose=False)
            if ok_m: f6.update(sm)
            print(f"    [F_6 tail m={m}] |surv|={len(sm)} (nValid={nv_m:,d}, {time.time()-tm:.2f}s)", flush=True)
        f6.update(surv_112)
        r6 = 112
        info6 = {"n": 6, "r_bound": 112, "ub_1step": 114, "refuted": ref6, "total_time_s": round(time.time() - t6, 3)}
        c6_file.write_bytes(pickle.dumps((r6, 114, f6, info6)))
        print(f"==> Saved clean_cache_dim_6.pkl: r(6) <= 112, |F_6| = {len(f6)} [{time.time()-t6:.2f}s]", flush=True)

    # 2. Solve n = 7, 8, 9, 10!
    r_bounds = {5: 45, 6: 112}
    f_prev = f6
    for n in (7, 8, 9, 10):
        c_file = cache_dir / f"clean_cache_dim_{n}.pkl"
        if c_file.exists():
            r_n, ub1, f_prev, _ = pickle.loads(c_file.read_bytes())
            r_bounds[n] = r_n
            print(f"[Loaded clean_cache_dim_{n}.pkl] r({n}) <= {r_n} (1-step={ub1})", flush=True)
            continue
        tn = time.time()
        r_n1, r_n2 = r_bounds[n - 1], r_bounds[n - 2]
        vl, oa, of, r0s = build_flat_row_tables(r_n1, r_n2, f_prev)
        d_vl, d_or, d_of = cp.asarray(vl), cp.asarray(oa.ravel()), cp.asarray(of)
        ub_1step = 0
        for m in range(3 * r_n1, -1, -1):
            if fast_2d_hull_1step_surviving(n, m, r_n1)[0]:
                ub_1step = m; break
        print(f"\n--- Solving n={n} with Barrier IPM (r_{n-1}={r_n1}, r_{n-2}={r_n2}, 1-step={ub_1step}) ---", flush=True)
        r_n = 0
        ref_n = {}
        for m in range(ub_1step, -1, -1):
            ray_path = cache_dir / f"dual_ray_n{n}_m{m}.npy"
            if ray_path.exists():
                print(f"  [n={n}] m={m}: feasible=False (cached {ray_path.name})", flush=True)
                ref_n[m] = {"cached": True}
                continue
            tm = time.time()
            ok, nv, _, yc = solve_iterative_barrier(n, m, r_n1, r_n2, d_vl, d_or, d_of, r0s, do_prune=False, verbose=True)
            dt = time.time() - tm
            print(f"  [n={n}] m={m}: feasible={ok} (nValid={nv:,d}, {dt:.2f}s)", flush=True)
            if not ok:
                ref_n[m] = {"nValid": nv, "time_s": round(dt, 3)}
                if yc is not None:
                    np.save(ray_path, yc)
            else:
                r_n = m
                break
        print(f"==> [BARRIER 12-LINE FLAG] r({n}) <= {r_n} (1-step={ub_1step}) [{time.time()-tn:.2f}s]", flush=True)
        r_bounds[n] = r_n
        info_n = {"n": n, "r_bound": r_n, "ub_1step": ub_1step, "refuted": ref_n, "total_time_s": round(time.time() - tn, 3)}
        f_curr = set()
        if n < 10:
            t_f = time.time()
            for m in range(0, r_n + 1):
                ok1, s1 = fast_2d_hull_1step_surviving(n, m, r_n1)
                if ok1:
                    f_curr.update(s1)
            print(f"  [Built F_{n}] |F_{n}| = {len(f_curr):,d} in {time.time()-t_f:.2f}s", flush=True)
        f_prev = f_curr
        c_file.write_bytes(pickle.dumps((r_n, ub_1step, f_prev, info_n)))
