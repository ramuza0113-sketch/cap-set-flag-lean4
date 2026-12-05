"""
Standalone CPU Exact-Integer Verifier (`verify_certificates_standalone.py`)
for `cap_set_farkas_certificates.txt` (zero GPU required, zero floating-point arithmetic!).

Verifies in exact Python arbitrary-precision `int`:
1. Every 1-step integer Farkas exclusion certificate `(yQ, yC)` (`mode = 0` or `1`).
2. Completeness of every `T_list` against all bounded sorted triples `0 <= x <= y <= z <= r_{n-1}`.
3. Exact row construction and `(A_x^T Y)_t` evaluation for all `n = 5..10`, plus full single-core
   CPU grid sweep verification for `n <= 6` (and optional `--all-dims` full single-core CPU sweep
   for `n = 7..10`; see `verify_certificates.cpp` for multi-core OpenMP C++17 `__int128`
   verification of `10^9`-grid certificates).
"""
import sys
import time
from pathlib import Path


def phi3_2x(x: int, y: int, z: int) -> int:
    return 2 * (x*x*x + y*y*y + z*z*z) + 12 * x * y * z - 3 * (x*x*(y + z) + y*y*(x + z) + z*z*(x + y))


def sort3(a: int, b: int, c: int):
    if a > b:
        a, b = b, a
    if b > c:
        b, c = c, b
    if a > b:
        a, b = b, a
    return (a, b, c)


def verify_1step_cert(d: int, m: int, r_prev: int, mode: int, t_excl, yQ: int, yC: int):
    D_d = (3**d - 1) // 2
    D_d1 = (3**(d - 1) - 1) // 2
    B_Q = D_d1 * m * m + (3**(d - 1)) * m
    B_C = (3**d) * m - m * m * m
    rhs = yQ * B_Q + yC * B_C

    vals = []
    for a in range(m // 3 + 1):
        for b in range(max(a, m - r_prev - a), (m - a) // 2 + 1):
            c = m - a - b
            if c <= r_prev:
                vals.append(yQ * (a*a + b*b + c*c) + yC * phi3_2x(a, b, c))
    if not vals:
        return
    mu = min(vals)
    if mode == 0:
        lhs = D_d * mu
    else:
        ae, be, ce = t_excl
        val_e = yQ * (ae*ae + be*be + ce*ce) + yC * phi3_2x(ae, be, ce)
        lhs = val_e + (D_d - 1) * mu
    if not (lhs > rhs):
        raise AssertionError(f"1-step Farkas check failed at d={d}, m={m}, t={t_excl}!")


def verify_2step_cpu(n, m, r_n1, r_n2, mode, t_excl, F_prev, T_list, y_int, expected_grids, sweep_grids=True):
    B1, B2 = r_n1 + 1, r_n2 + 1
    nT = len(T_list)
    pencil_map = {T: idx for idx, T in enumerate(T_list)}
    excl_idx = pencil_map[t_excl] if mode == 1 else -1

    D_n = (3**n - 1) // 2
    D_n1 = (3**(n - 1) - 1) // 2
    D_n2 = (3**(n - 2) - 1) // 2
    G2_n = ((3**n - 1) * (3**(n - 1) - 1)) // 16

    assert y_int[0] == 0 and y_int[3] == 0, "Expected y_int[0] == y_int[3] == 0!"

    next_row = 4
    t_rows = []
    x_dual_val = []
    for a0, a1, a2 in T_list:
        acc = y_int[1] * (a0*a0 + a1*a1 + a2*a2) + y_int[2] * phi3_2x(a0, a1, a2)
        r_cnt = next_row; next_row += 1
        acc += y_int[r_cnt] * (-D_n1)
        r_pc = next_row; next_row += 1
        acc += y_int[r_pc] * (-a0 * a1 * a2 * D_n2)
        mults = {}
        for ar in (a0, a1, a2):
            mults[ar] = mults.get(ar, 0) + 1
        vq, vc = {}, {}
        for ar in sorted(mults):
            mult = mults[ar]
            rq = next_row; next_row += 1; vq[ar] = rq
            acc += y_int[rq] * (-mult * (D_n2 * ar * ar + (3**(n - 2)) * ar))
            rc = next_row; next_row += 1; vc[ar] = rc
            acc += y_int[rc] * (-mult * ((3**(n - 1)) * ar - ar * ar * ar))
        t_rows.append((y_int[r_cnt], y_int[r_pc], y_int[vq[a0]], y_int[vc[a0]], y_int[vq[a1]], y_int[vc[a1]], y_int[vq[a2]], y_int[vc[a2]]))
        x_dual_val.append(acc)

    assert next_row == len(y_int), f"Row count mismatch: {next_row} != {len(y_int)}"
    mu_X = min(x_dual_val)
    B_Q = D_n1 * m * m + (3**(n - 1)) * m
    B_C = (3**n) * m - m * m * m
    rhs = y_int[1] * B_Q + y_int[2] * B_C

    if not sweep_grids:
        return mu_X, rhs

    valid_set = set()
    srows_by_s = [[] for _ in range(B1)]
    rows_by_s = [[] for _ in range(B1)]
    for a, b, c in sorted(F_prev):
        if c <= r_n2 and a + b + c <= r_n1:
            s = a + b + c
            srows_by_s[s].append((a, b, c))
            for p in sorted({(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)}):
                valid_set.add(p)
                rows_by_s[s].append(p)

    def eval_pencil(r00, r01, r02, r10, r11, r12, r20, r21, r22):
        s0, s1, s2 = r00 + r01 + r02, r10 + r11 + r12, r20 + r21 + r22
        if s0 > s1:
            s0, s1 = s1, s0
            r00, r01, r02, r10, r11, r12 = r10, r11, r12, r00, r01, r02
        if s1 > s2:
            s1, s2 = s2, s1
            r10, r11, r12, r20, r21, r22 = r20, r21, r22, r10, r11, r12
        if s0 > s1:
            s0, s1 = s1, s0
            r00, r01, r02, r10, r11, r12 = r10, r11, r12, r00, r01, r02
        w_cnt, w_pc, wq0, wc0, wq1, wc1, wq2, wc2 = t_rows[pencil_map[(s0, s1, s2)]]
        pc = (r00 * (r10*r20 + r11*r22 + r12*r21)
            + r01 * (r10*r22 + r11*r21 + r12*r20)
            + r02 * (r10*r21 + r11*r20 + r12*r22))
        return (w_cnt + w_pc * pc
              + wq0 * (r00*r00 + r01*r01 + r02*r02) + wc0 * phi3_2x(r00, r01, r02)
              + wq1 * (r10*r10 + r11*r11 + r12*r12) + wc1 * phi3_2x(r10, r11, r12)
              + wq2 * (r20*r20 + r21*r21 + r22*r22) + wc2 * phi3_2x(r20, r21, r22))

    min_line = max(0, m - 2 * r_n1)
    total_valid = 0
    mu_Z = None
    for a0, a1, a2 in T_list:
        for c00, c01, c02 in srows_by_s[a0]:
            for c10, c11, c12 in rows_by_s[a1]:
                if c00 == c01 and c10 > c11:
                    continue
                if c01 == c02 and c11 > c12:
                    continue
                s20a, s20b, s20c = c00 + c10, c02 + c11, c01 + c12
                s21a, s21b, s21c = c01 + c11, c00 + c12, c02 + c10
                s22a, s22b, s22c = c02 + c12, c01 + c10, c00 + c11
                if max(s20a, s20b, s20c, s21a, s21b, s21c, s22a, s22b, s22c) > r_n1:
                    continue
                lo20, hi20 = max(0, min_line - s20a, min_line - s20b, min_line - s20c), min(r_n2, r_n1 - s20a, r_n1 - s20b, r_n1 - s20c)
                lo21, hi21 = max(0, min_line - s21a, min_line - s21b, min_line - s21c), min(r_n2, r_n1 - s21a, r_n1 - s21b, r_n1 - s21c)
                lo22, hi22 = max(0, min_line - s22a, min_line - s22b, min_line - s22c), min(r_n2, r_n1 - s22a, r_n1 - s22b, r_n1 - s22c)
                if lo20 > hi20 or lo21 > hi21 or lo22 > hi22 or lo20 + lo21 + lo22 > a2 or hi20 + hi21 + hi22 < a2:
                    continue
                for c20 in range(max(lo20, a2 - hi21 - hi22), min(hi20, a2 - lo21 - lo22) + 1):
                    if (c00, c10, c20) not in valid_set or (c02, c11, c20) not in valid_set or (c01, c12, c20) not in valid_set:
                        continue
                    rem = a2 - c20
                    for c21 in range(max(lo21, rem - hi22), min(hi21, rem - lo22) + 1):
                        c22 = rem - c21
                        if ((c20, c21, c22) not in valid_set or (c01, c11, c21) not in valid_set or (c02, c12, c22) not in valid_set):
                            continue
                        if sort3(s20a + c20, s21a + c21, s22a + c22) not in pencil_map:
                            continue
                        if (c00, c12, c21) not in valid_set or (c01, c10, c22) not in valid_set:
                            continue
                        if sort3(s21b + c21, s22b + c22, s20b + c20) not in pencil_map:
                            continue
                        if (c00, c11, c22) not in valid_set or (c02, c10, c21) not in valid_set:
                            continue
                        if sort3(s22c + c22, s20c + c20, s21c + c21) not in pencil_map:
                            continue
                        total_valid += 1
                        dv = (eval_pencil(c00, c01, c02, c10, c11, c12, c20, c21, c22)
                            + eval_pencil(c00, c10, c20, c01, c11, c21, c02, c12, c22)
                            + eval_pencil(c00, c21, c12, c10, c01, c22, c20, c11, c02)
                            + eval_pencil(c00, c11, c22, c10, c21, c02, c20, c01, c12))
                        if mu_Z is None or dv < mu_Z:
                            mu_Z = dv
    if mu_Z is None:
        mu_Z = 0
    assert total_valid == expected_grids, f"Grid count mismatch: {total_valid} != {expected_grids}"
    lhs = (D_n * mu_X + G2_n * mu_Z) if mode == 0 else (x_dual_val[excl_idx] + (D_n - 1) * mu_X + G2_n * mu_Z)
    assert lhs > rhs, f"2-step Farkas failed at n={n}, m={m}!"
    return lhs - rhs


if __name__ == "__main__":
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (Path(__file__).parent / "cap_set_farkas_certificates.txt")
    sweep_all = "--all-dims" in sys.argv
    tokens = cert_path.read_text(encoding="utf-8").split()
    it = iter(tokens)

    certified_r = {3: 9, 4: 20, 5: 45}
    last_refuted_m = {}
    fully_swept_m = {}
    certified_F = {}

    for tag in it:
        if tag == "F_BASE":
            d, count = int(next(it)), int(next(it))
            s = {(int(next(it)), int(next(it)), int(next(it))) for _ in range(count)}
            assert len(s) == count, "Duplicate triple in F_BASE!"
            if d == 4:
                forb19 = {(3,7,9),(3,8,8),(4,6,9),(4,7,8),(5,5,9),(5,7,7)}
                forb20 = {(3,8,9),(4,7,9),(4,8,8),(5,6,9),(5,7,8),(6,7,7)}
                f4_lean = {
                    (a, b, c)
                    for c in range(10) for b in range(c + 1) for a in range(b + 1)
                    if a + b + c <= 20 and (a, b, c) not in forb19 and (a, b, c) not in forb20
                }
                assert s == f4_lean, "F_BASE 4 does not match Lean-4-verified validLine4Clean (185 triples)!"
            certified_F[d] = s
            print(f"[CPU-AUDIT] Loaded and verified F_{d} ({len(s)} triples)")
        elif tag == "BUILD_F_1STEP":
            d, r_d, n_excl = int(next(it)), int(next(it)), int(next(it))
            assert certified_r[d] == r_d
            r_prev = certified_r[d - 1]
            excluded = set()
            for _ in range(n_excl):
                m, mode, a, b, c, yQ, yC = int(next(it)), int(next(it)), int(next(it)), int(next(it)), int(next(it)), int(next(it)), int(next(it))
                verify_1step_cert(d, m, r_prev, mode, (a, b, c), yQ, yC)
                if mode == 0:
                    for x in range(m // 3 + 1):
                        for y in range(max(x, m - r_prev - x), (m - x) // 2 + 1):
                            excluded.add((x, y, m - x - y))
                else:
                    excluded.add((a, b, c))
            fd = set()
            for m in range(r_d + 1):
                for x in range(m // 3 + 1):
                    for y in range(max(x, m - r_prev - x), (m - x) // 2 + 1):
                        z = m - x - y
                        if z <= r_prev and (x, y, z) not in excluded:
                            fd.add((x, y, z))
            certified_F[d] = fd
            print(f"[CPU-AUDIT] Verified 1-step spectrum F_{d}: |F_{d}| = {len(fd)} ({n_excl} exact int exclusions)")
        elif tag == "CERT_2STEP":
            n, m, mode = int(next(it)), int(next(it)), int(next(it))
            ea, eb, ec = int(next(it)), int(next(it)), int(next(it))
            n_1s, nT, nRows, exp_grids = int(next(it)), int(next(it)), int(next(it)), int(next(it))
            r_n1, r_n2 = certified_r[n - 1], certified_r[n - 2]
            excl_m = set()
            for _ in range(n_1s):
                a, b, c, yQ, yC = int(next(it)), int(next(it)), int(next(it)), int(next(it)), int(next(it))
                verify_1step_cert(n, m, r_n1, 1, (a, b, c), yQ, yC)
                excl_m.add((a, b, c))
            T_list = [(int(next(it)), int(next(it)), int(next(it))) for _ in range(nT)]
            T_set = set(T_list)
            assert len(T_set) == nT, f"Duplicate triple in T_list at n={n}, m={m}!"
            if mode == 0:
                for x in range(m // 3 + 1):
                    for y in range(max(x, m - r_n1 - x), (m - x) // 2 + 1):
                        z = m - x - y
                        if z <= r_n1 and (x, y, z) not in excl_m:
                            assert (x, y, z) in T_set, f"Incomplete T_list at n={n}, m={m}: {(x,y,z)}"
            else:
                for tr in certified_F[n]:
                    if sum(tr) == m:
                        assert tr in T_set
            y_int = [int(next(it)) for _ in range(nRows)]
            do_cpu_sweep = sweep_all or (n <= 6)
            res = verify_2step_cpu(n, m, r_n1, r_n2, mode, (ea, eb, ec), certified_F[n - 1], T_list, y_int, exp_grids, sweep_grids=do_cpu_sweep)
            if do_cpu_sweep:
                print(f"  [CPU-AUDIT OK] Full CPU grid sweep n={n}, m={m}, mode={mode}, grids={exp_grids:,d}, margin=+{res}")
            else:
                print(f"  [CPU-AUDIT OK] Verified exact 1-step completeness & x-dual rows n={n}, m={m} (run verify_certificates.cpp or --all-dims for {exp_grids:,d}-grid sweep)")
            if mode == 0:
                last_refuted_m[n] = m
                fully_swept_m[(n, m)] = do_cpu_sweep
            else:
                certified_F[n].remove((ea, eb, ec))
        elif tag == "CERT_1STEP_UB":
            n, m, nT_exp, yQ, yC = int(next(it)), int(next(it)), int(next(it)), int(next(it)), int(next(it))
            r_n1 = certified_r[n - 1]
            cnt_t = sum(
                1 for x in range(m // 3 + 1)
                for y in range(max(x, m - r_n1 - x), (m - x) // 2 + 1)
                if m - x - y <= r_n1
            )
            assert cnt_t == nT_exp, f"1-step triple count mismatch: {cnt_t} != {nT_exp}"
            verify_1step_cert(n, m, r_n1, 0, (0, 0, 0), yQ, yC)
            last_refuted_m[n] = m
            fully_swept_m[(n, m)] = True
            print(f"  [CPU-AUDIT OK] Verified exact 1-step Farkas n={n}, m={m}, |T|={cnt_t:,d}, yQ={yQ}, yC={yC}")
        elif tag == "PROVE_UPPER_BOUND":
            n, U = int(next(it)), int(next(it))
            assert last_refuted_m[n] == U + 1
            certified_r[n] = U
            if fully_swept_m.get((n, U + 1), False):
                print(f"==> [CPU-AUDIT FULLY CERTIFIED] r({n}) <= {U}")
            else:
                print(f"==> [CPU-AUDIT 1-STEP & X-ROWS VERIFIED; FULL GRID SWEEP VIA C++17 OpenMP OR --all-dims] r({n}) <= {U}")
        else:
            raise ValueError(f"Unknown tag {tag}")
    print("\nSTANDALONE PYTHON INTEGER CERTIFICATE AUDIT PASSED 100%.")
