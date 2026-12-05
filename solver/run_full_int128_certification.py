"""
End-to-End Exact 128-Bit Integer Farkas Certificate Packager & Auditor
for Dimensions n = 6, 7, 8, 9, 10 of the Cap Set Problem in AG(n, 3).

Outputs:
1. `c:/Users/hashi/AI B/cap_set_2026/cap_set_farkas_certificates.txt`:
   Plain-ASCII certificate transcript read by `verify_certificates.cpp` (`0` floats).
2. `c:/Users/hashi/AI B/cap_set_2026/verified_records_master.json`:
   Single source of truth for auto-generating all LaTeX macros and tables (`0` hand-typed numbers).
"""
import json
import time
import pickle
import hashlib
from pathlib import Path
import numpy as np
import cupy as cp
from certify_exact_int_duals import (
    build_flat_row_tables,
    build_indexing_structures,
    certify_int128_dual,
    certify_1step_exclusions,
    solve_single_2step_excl_dual,
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


if __name__ == "__main__":
    t_start = time.time()
    base = Path(__file__).parent

    # 0. Load Lean-4-verified F_4 (185 triples):
    _, _, f4_clean, _ = pickle.loads((base / "clean_cache_dim_4.pkl").read_bytes())
    assert len(f4_clean) == 185

    cert_lines = []
    cert_lines.append(f"F_BASE 4 {len(f4_clean)}")
    for a, b, c in sorted(f4_clean):
        cert_lines.append(f"{a} {b} {c}")

    r_certified = {3: 9, 4: 20, 5: 45}
    F_certified = {4: set(f4_clean)}

    # Helper to emit `BUILD_F_1STEP d r_d` with 100% integer `(yQ, yC)` exclusions:
    def build_and_emit_f_1step(d):
        r_d = r_certified[d]
        r_prev = r_certified[d - 1]
        fd = set()
        all_excl = []
        for m in range(0, r_d + 1):
            surv_m, excl_m = certify_1step_exclusions(d, m, r_prev)
            fd.update(surv_m)
            for mode, (a, b, c), yQ, yC in excl_m:
                all_excl.append((m, mode, a, b, c, yQ, yC))
        cert_lines.append(f"BUILD_F_1STEP {d} {r_d} {len(all_excl)}")
        for m, mode, a, b, c, yQ, yC in all_excl:
            cert_lines.append(f"{m} {mode} {a} {b} {c} {yQ} {yC}")
        F_certified[d] = fd
        print(f"[1-Step Spectrum] Certified F_{d}: |F_{d}| = {len(fd)} ({len(all_excl)} exact int exclusions)", flush=True)
        return fd

    # 1. Build F_5 via 1-step integer exclusions (`|F_5_1step| = 1624`):
    f5_1step = build_and_emit_f_1step(5)
    _, _, f5_clean, _ = pickle.loads((base / "clean_cache_dim_5.pkl").read_bytes())
    diff_f5 = sorted(f5_1step - f5_clean)
    print(f"  Checking if F_5 needs 2-step exclusions ({len(diff_f5)} candidates)...", flush=True)
    # Certify the 27 2-step exclusions in F_5 (`m = 40..45`) using F_4 so `F_5` matches `f5_clean` (`1597`) 100%!
    vl4, oa4, of4, r0s4 = build_flat_row_tables(20, 9, F_certified[4])
    d_vl4, d_or4, d_of4 = cp.asarray(vl4), cp.asarray(oa4.ravel()), cp.asarray(of4)
    by_m5 = {}
    for tr in diff_f5:
        by_m5.setdefault(sum(tr), []).append(tr)
    for m5, tr_list in sorted(by_m5.items()):
        cur_T5 = {t for t in F_certified[5] if sum(t) == m5}
        rem5 = list(tr_list)
        while rem5:
            prog5 = False
            next_rem5 = []
            for tr_ex in rem5:
                yc = solve_single_2step_excl_dual(5, m5, 20, 9, d_vl4, d_or4, d_of4, r0s4, cur_T5, tr_ex)
                if yc is None:
                    next_rem5.append(tr_ex)
                    continue
                idx5 = build_indexing_structures(5, m5, 20, 9, cur_T5, r0s4)
                c_res = certify_int128_dual(idx5, d_vl4, d_or4, d_of4, yc, excl_t_idx=idx5["T_list"].index(tr_ex))
                T_ord = idx5["T_list"]
                cert_lines.append(f"CERT_2STEP 5 {m5} 1 {tr_ex[0]} {tr_ex[1]} {tr_ex[2]} 0 {len(T_ord)} {c_res['nRows']} {c_res['total_valid_grids']}")
                for a, b, c in T_ord:
                    cert_lines.append(f"{a} {b} {c}")
                cert_lines.append(" ".join(str(v) for v in c_res["y_int"]))
                F_certified[5].remove(tr_ex)
                cur_T5.remove(tr_ex)
                prog5 = True
            assert prog5, f"Failed 2-step exclusion of {next_rem5} in F_5!"
            rem5 = next_rem5
    assert F_certified[5] == f5_clean
    print(f"  [OK] Certified exact F_5 (`|F_5| = {len(F_certified[5])}`) in 128-bit integer arithmetic!", flush=True)

    # 2. Certify `r(6) <= 112` (`m = 113` refutation) + `F_6` (`|F_6| = 16784`):
    vl5, oa5, of5, r0s5 = build_flat_row_tables(45, 20, F_certified[5])
    d_vl5, d_or5, d_of5 = cp.asarray(vl5), cp.asarray(oa5.ravel()), cp.asarray(of5)

    def emit_upper_bound_cert(n):
        r_n1, r_n2 = r_certified[n - 1], r_certified[n - 2]
        # Compute exact 1-step upper bound `ub1` from `r_n1`:
        ub1 = 0
        for m in range(3 * r_n1, -1, -1):
            s_m, _ = certify_1step_exclusions(n, m, r_n1)
            if s_m:
                ub1 = m
                break

        # Find lowest `m_ref` having a saved 2-step dual ray `dual_ray_n{n}_m*.npy`:
        ray_files = sorted(base.glob(f"dual_ray_n{n}_m*.npy"))
        ray_ms = sorted([int(p.stem.split("_m")[1]) for p in ray_files]) if ray_files else []
        if ray_ms and ray_ms[0] <= ub1:
            m_ref = ray_ms[0]
            r_n = m_ref - 1
            vl, oa, of, r0s = build_flat_row_tables(r_n1, r_n2, F_certified[n - 1])
            d_vl, d_or, d_of = cp.asarray(vl), cp.asarray(oa.ravel()), cp.asarray(of)

            surv_1s, excl_1s = certify_1step_exclusions(n, m_ref, r_n1)
            assert all(md == 1 for md, _, _, _ in excl_1s), f"m={m_ref} already 1-step infeasible at n={n}?"
            idx_info = build_indexing_structures(n, m_ref, r_n1, r_n2, surv_1s, r0s)
            y_float = np.load(base / f"dual_ray_n{n}_m{m_ref}.npy")
            c_res = certify_int128_dual(idx_info, d_vl, d_or, d_of, y_float, excl_t_idx=None)

            T_ord = idx_info["T_list"]
            cert_lines.append(f"CERT_2STEP {n} {m_ref} 0 0 0 0 {len(excl_1s)} {len(T_ord)} {c_res['nRows']} {c_res['total_valid_grids']}")
            for _, (a, b, c), yQ, yC in excl_1s:
                cert_lines.append(f"{a} {b} {c} {yQ} {yC}")
            for a, b, c in T_ord:
                cert_lines.append(f"{a} {b} {c}")
            cert_lines.append(" ".join(str(v) for v in c_res["y_int"]))
            cert_lines.append(f"PROVE_UPPER_BOUND {n} {r_n}")
            r_certified[n] = r_n
            print(f"==> [INT128 2-STEP CERTIFIED] r({n}) <= {r_n} (m={m_ref}, grids={c_res['total_valid_grids']:,d}, margin=+{c_res['strict_margin']})", flush=True)
            c_res["ub_1step"] = ub1
            c_res["cert_type"] = "2step_int128"
            return r_n, c_res
        else:
            # Certify `r_n = ub1` directly via exact 1-step integer Farkas certificate at `m_ref = ub1 + 1`!
            r_n = ub1
            m_ref = ub1 + 1
            surv_ref, excl_ref = certify_1step_exclusions(n, m_ref, r_n1)
            assert len(surv_ref) == 0 and len(excl_ref) == 1 and excl_ref[0][0] == 0
            _, _, yQ, yC = excl_ref[0]
            D_n = (3**n - 1) // 2
            D_n1 = (3**(n - 1) - 1) // 2
            G2_n = ((3**n - 1) * (3**(n - 1) - 1)) // 16
            B_Q = D_n1 * m_ref * m_ref + (3**(n - 1)) * m_ref
            B_C = (3**n) * m_ref - (m_ref**3)
            vals = []
            for a in range(m_ref // 3 + 1):
                for b in range(max(a, m_ref - r_n1 - a), (m_ref - a) // 2 + 1):
                    c = m_ref - a - b
                    if c <= r_n1:
                        vals.append(yQ * (a*a + b*b + c*c) + yC * (2*(a**3+b**3+c**3) + 12*a*b*c - 3*(a*a*(b+c)+b*b*(a+c)+c*c*(a+b))))
            nT_m = len(vals)
            mu = min(vals)
            lhs_ex = D_n * mu
            rhs_ex = yQ * B_Q + yC * B_C
            margin = lhs_ex - rhs_ex
            assert margin > 0
            cert_lines.append(f"CERT_1STEP_UB {n} {m_ref} {nT_m} {yQ} {yC}")
            cert_lines.append(f"PROVE_UPPER_BOUND {n} {r_n}")
            r_certified[n] = r_n
            print(f"==> [EXACT 1-STEP + LEAN4 CERTIFIED] r({n}) <= {r_n} (m={m_ref}, |T|={nT_m:,d}, yQ={yQ}, yC={yC}, margin=+{margin})", flush=True)
            c_res = {
                "n": n, "m": m_ref, "ub_1step": ub1, "cert_type": "1step_int_and_lean4",
                "nT": nT_m, "nRows": 2, "total_valid_grids": 0,
                "D_n": str(D_n), "G2_n": str(G2_n),
                "mu_X": str(mu), "mu_Z": "0",
                "lhs_exact": str(lhs_ex), "rhs_exact": str(rhs_ex), "strict_margin": str(margin),
            }
            return r_n, c_res

    r6, cert6 = emit_upper_bound_cert(6)
    assert r6 == 112

    # Build 1-step F_6 and certify the exact 2-step exclusions in `clean_cache_dim_6.pkl` (`m = 110, 111, 112`):
    f6_1step = build_and_emit_f_1step(6)
    _, _, f6_clean, _ = pickle.loads((base / "clean_cache_dim_6.pkl").read_bytes())
    diff_f6 = sorted(f6_1step - f6_clean)
    print(f"  Certifying {len(diff_f6)} 2-step exclusions in F_6 (including the 54 non-Potechin m=112 triples)...", flush=True)
    by_m6 = {}
    for tr in diff_f6:
        by_m6.setdefault(sum(tr), []).append(tr)
    for m6, tr_list in sorted(by_m6.items()):
        cur_T6 = {t for t in F_certified[6] if sum(t) == m6}
        # Note: order exclusions so easy ones go first; if iterative, try passes!
        rem = list(tr_list)
        while rem:
            progressed = False
            next_rem = []
            for tr_ex in rem:
                yc = solve_single_2step_excl_dual(6, m6, 45, 20, d_vl5, d_or5, d_of5, r0s5, cur_T6, tr_ex)
                if yc is None:
                    next_rem.append(tr_ex)
                    continue
                idx6 = build_indexing_structures(6, m6, 45, 20, cur_T6, r0s5)
                c_res = certify_int128_dual(idx6, d_vl5, d_or5, d_of5, yc, excl_t_idx=idx6["T_list"].index(tr_ex))
                T_ord = idx6["T_list"]
                cert_lines.append(f"CERT_2STEP 6 {m6} 1 {tr_ex[0]} {tr_ex[1]} {tr_ex[2]} 0 {len(T_ord)} {c_res['nRows']} {c_res['total_valid_grids']}")
                for a, b, c in T_ord:
                    cert_lines.append(f"{a} {b} {c}")
                cert_lines.append(" ".join(str(v) for v in c_res["y_int"]))
                F_certified[6].remove(tr_ex)
                cur_T6.remove(tr_ex)
                progressed = True
            if not progressed:
                print(f"  [Note] Kept {len(next_rem)} conservative triples at m={m6}: {next_rem}")
                break
            rem = next_rem
    m112_surv = sorted(t for t in F_certified[6] if sum(t) == 112)
    print(f"  [OK] Certified F_6 (`|F_6| = {len(F_certified[6])}`), surviving m=112 triples = {m112_surv}", flush=True)
    assert m112_surv == [(22, 45, 45), (36, 36, 40)]

    # 3. Certify `n = 7, 8, 9, 10`!
    certs_by_dim = {6: cert6}
    for n in (7, 8, 9, 10):
        rn, cn = emit_upper_bound_cert(n)
        certs_by_dim[n] = cn
        # Only need `F_n` on disk if `n+1` uses a 2-step certificate!
        if n < 10 and list(base.glob(f"dual_ray_n{n+1}_m*.npy")):
            build_and_emit_f_1step(n)

    cert_txt_path = base / "cap_set_farkas_certificates.txt"
    cert_txt_path.write_text("\n".join(cert_lines) + "\n", encoding="utf-8")
    cert_sha = sha256_file(cert_txt_path)
    print(f"\nSaved {cert_txt_path} ({cert_txt_path.stat().st_size / (1024*1024):.2f} MB, SHA256={cert_sha})", flush=True)

    master = {
        "project": "Recursive Codimension-2 Affine-Plane Flag Hierarchy and Exact Farkas Bounds for Cap Sets in AG(n, 3)",
        "certified_bounds": {str(k): v for k, v in sorted(r_certified.items())},
        "potechin_m112_surviving_triples": [list(t) for t in m112_surv],
        "certificate_file": cert_txt_path.name,
        "certificate_size_bytes": cert_txt_path.stat().st_size,
        "certificate_sha256": cert_sha,
        "dimensions_6_to_10": {
            str(n): {
                "upper_bound": certs_by_dim[n]["m"] - 1,
                "refuted_m": certs_by_dim[n]["m"],
                "ub_1step": certs_by_dim[n]["ub_1step"],
                "nT_pencils": certs_by_dim[n]["nT"],
                "nRows_dual": certs_by_dim[n]["nRows"],
                "total_valid_grids": certs_by_dim[n]["total_valid_grids"],
                "D_n": certs_by_dim[n]["D_n"],
                "G2_n": certs_by_dim[n]["G2_n"],
                "mu_X": certs_by_dim[n]["mu_X"],
                "mu_Z": certs_by_dim[n]["mu_Z"],
                "lhs_exact": certs_by_dim[n]["lhs_exact"],
                "rhs_exact": certs_by_dim[n]["rhs_exact"],
                "strict_margin": certs_by_dim[n]["strict_margin"],
            }
            for n in (6, 7, 8, 9, 10)
        },
        "total_certification_time_s": round(time.time() - t_start, 2),
    }
    master_path = base / "verified_records_master.json"
    master_path.write_text(json.dumps(master, indent=2), encoding="utf-8")
    print(f"Saved {master_path}!", flush=True)
