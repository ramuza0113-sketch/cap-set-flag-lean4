"""
Auto-generate `CapSetFlag/ExactSmallCaps.lean` and `CapSetFlag.lean` (zero hand-typed numbers!)
proving in pure Lean 4 kernel (`0 sorry`, `0 native_decide`, standard 3 axioms only):
  - `lowerBound_1..6` (`r(1)>=2, r(2)>=4, r(3)>=9, r(4)>=20, r(5)>=45, r(6)>=112`)
  - `upperBound_0..5` (`r(0)<=1, r(1)<=2, r(2)<=4, r(3)<=9, r(4)<=20, r(5)<=45`)
  - `upperBound_5_1step : UpperBound 5 48`, `upperBound_6_1step : UpperBound 6 114`!
"""
import pickle
from pathlib import Path
import yaml
from generate_lean_exact_small_caps import solve_2step_exact_int_cert
from fast_exact_12line_solver import phi3_2x_py


def exact_int_verify_and_format(prefix, n_dim, M_target, R1, R2, valid_sorted_lines, forbidden_sorted_set=None):
    n = n_dim - 2
    p_map, w_int, _, _, _ = solve_2step_exact_int_cert(
        n_dim, M_target, R1, R2, valid_sorted_lines, forbidden_sorted_set
    )
    yQ = int(w_int[p_map[("yQ",)]])
    yC = int(w_int[p_map[("yC",)]])

    T_list = []
    for c in range(min(M_target, R1), -1, -1):
        for b in range(min(c, M_target - c), -1, -1):
            a = M_target - c - b
            if 0 <= a <= b:
                T_list.append((a, b, c))

    def wCnt_py(T): return int(w_int[p_map[("wCnt", T)]]) if ("wCnt", T) in p_map else 0
    def wPC_py(T): return int(w_int[p_map[("wPC", T)]]) if ("wPC", T) in p_map else 0
    def wQ_py(T, ar): return int(w_int[p_map[("wQ", T, ar)]]) if ("wQ", T, ar) in p_map else 0
    def wC_py(T, ar): return int(w_int[p_map[("wC", T, ar)]]) if ("wC", T, ar) in p_map else 0

    x_vals = {}
    for T in T_list:
        a0, a1, a2 = T
        sub = (3**(n+1) - 1) * wCnt_py(T) + (3**n - 1) * a0 * a1 * a2 * wPC_py(T)
        for ar in (a0, a1, a2):
            sub += wQ_py(T, ar) * ((3**n - 1)*ar*ar + 2*(3**n)*ar)
            sub += wC_py(T, ar) * (2 * ((3**(n+1))*ar - ar**3))
        x_vals[T] = yQ * (a0*a0 + a1*a1 + a2*a2) + yC * phi3_2x_py(a0, a1, a2) - 12 * sub

    muX = min(x_vals.values())
    muForb = min(x_vals[T] for T in forbidden_sorted_set) if forbidden_sorted_set else None

    rows_by_s = [[] for _ in range(R1 + 1)]
    srows_by_s = [[] for _ in range(R1 + 1)]
    vl_set = set()
    for (a, b, c) in sorted(valid_sorted_lines):
        if c <= R2 and a + b + c <= R1:
            srows_by_s[a+b+c].append((a, b, c))
            for p in sorted({(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)}):
                rows_by_s[a+b+c].append(p)
                vl_set.add(p)

    def pval_int(r00,r01,r02,r10,r11,r12,r20,r21,r22):
        s0, s1, s2 = r00+r01+r02, r10+r11+r12, r20+r21+r22
        Tp = tuple(sorted((s0, s1, s2)))
        pc = (r00*(r10*r20+r11*r22+r12*r21) + r01*(r10*r22+r11*r21+r12*r20) + r02*(r10*r21+r11*r20+r12*r22))
        return (wCnt_py(Tp) + wPC_py(Tp)*pc
            + wQ_py(Tp, s0)*(r00**2+r01**2+r02**2) + wC_py(Tp, s0)*phi3_2x_py(r00,r01,r02)
            + wQ_py(Tp, s1)*(r10**2+r11**2+r12**2) + wC_py(Tp, s1)*phi3_2x_py(r10,r11,r12)
            + wQ_py(Tp, s2)*(r20**2+r21**2+r22**2) + wC_py(Tp, s2)*phi3_2x_py(r20,r21,r22))

    min_z = None
    minL = max(0, M_target - 2 * R1)
    for (a0, a1, a2) in T_list:
        for (c00, c01, c02) in srows_by_s[a0]:
            for (c10, c11, c12) in rows_by_s[a1]:
                s20a, s20b, s20c = c00+c10, c02+c11, c01+c12
                s21a, s21b, s21c = c01+c11, c00+c12, c02+c10
                s22a, s22b, s22c = c02+c12, c01+c10, c00+c11
                if max(s20a,s20b,s20c,s21a,s21b,s21c,s22a,s22b,s22c) > R1:
                    continue
                lo0, hi0 = max(0, minL-s20a, minL-s20b, minL-s20c), min(R2, R1-s20a, R1-s20b, R1-s20c)
                lo1, hi1 = max(0, minL-s21a, minL-s21b, minL-s21c), min(R2, R1-s21a, R1-s21b, R1-s21c)
                lo2, hi2 = max(0, minL-s22a, minL-s22b, minL-s22c), min(R2, R1-s22a, R1-s22b, R1-s22c)
                if lo0>hi0 or lo1>hi1 or lo2>hi2 or lo0+lo1+lo2>a2 or hi0+hi1+hi2<a2:
                    continue
                for c20 in range(max(lo0, a2-hi1-hi2), min(hi0, a2-lo1-lo2)+1):
                    if (c00,c10,c20) not in vl_set or (c02,c11,c20) not in vl_set or (c01,c12,c20) not in vl_set:
                        continue
                    rem = a2 - c20
                    for c21 in range(max(lo1, rem-hi2), min(hi1, rem-lo2)+1):
                        c22 = rem - c21
                        if ((c20,c21,c22) in vl_set and (c01,c11,c21) in vl_set and (c02,c12,c22) in vl_set
                                and (c00,c12,c21) in vl_set and (c01,c10,c22) in vl_set
                                and (c00,c11,c22) in vl_set and (c02,c10,c21) in vl_set):
                            gv = (pval_int(c00,c01,c02,c10,c11,c12,c20,c21,c22)
                                + pval_int(c00,c10,c20,c01,c11,c21,c02,c12,c22)
                                + pval_int(c00,c21,c12,c10,c01,c22,c20,c11,c02)
                                + pval_int(c00,c11,c22,c10,c21,c02,c20,c01,c12))
                            if min_z is None or gv < min_z:
                                min_z = gv
    muZ = min_z if min_z is not None else 10**12

    rhs_Q = (3**(n+1) - 1) * (M_target**2) + 2 * (3**(n+1)) * M_target
    rhs_C = 2 * ((3**(n+2)) * M_target - (M_target**3))
    D1 = 3**(n+2) - 1
    D2 = (3**(n+2) - 1) * (3**(n+2) - 3)
    lhs = yQ * rhs_Q + yC * rhs_C
    rhs = (2 * muForb + (D1 - 2) * muX + D2 * muZ) if forbidden_sorted_set else (D1 * muX + D2 * muZ)
    assert lhs < rhs, f"EXACT INT CHECK FAILED for {prefix}: {lhs} >= {rhs}"

    def fmt_z(v):
        return f"({v})" if v < 0 else str(v)

    def raw_int_lit(v):
        return f"(Int.ofNat {v})" if v >= 0 else f"(Int.negSucc {-v - 1})"

    def emit_bst_int(kv_list, key_var="k"):
        if not kv_list:
            return "(Int.ofNat 0)"
        if len(kv_list) == 1:
            k0, v0 = kv_list[0]
            return f"(if Nat.beq {key_var} {k0} then {raw_int_lit(v0)} else (Int.ofNat 0))"
        mid = len(kv_list) // 2
        k_mid = kv_list[mid][0]
        left = emit_bst_int(kv_list[:mid], key_var)
        right = emit_bst_int(kv_list[mid:], key_var)
        return f"(if Nat.ble ({key_var} + 1) {k_mid} then {left} else {right})"

    B = R1 + 1
    kv_cnt, kv_pc, kv_q, kv_c = [], [], [], []
    for T in sorted(T_list):
        a, b, c = T
        idx2 = a * B + b
        if wCnt_py(T) != 0:
            kv_cnt.append((idx2, wCnt_py(T)))
        if wPC_py(T) != 0:
            kv_pc.append((idx2, wPC_py(T)))
        for ar in sorted(set(T)):
            idx3 = idx2 * B + ar
            if wQ_py(T, ar) != 0:
                kv_q.append((idx3, wQ_py(T, ar)))
            if wC_py(T, ar) != 0:
                kv_c.append((idx3, wC_py(T, ar)))
    kv_cnt.sort(); kv_pc.sort(); kv_q.sort(); kv_c.sort()

    lines = []
    lines.append(f"private def {prefix}_wCnt (t : ℕ × ℕ × ℕ) : ℤ := if Nat.beq (t.1 + t.2.1 + t.2.2) {M_target} then (let k := t.1 * {B} + t.2.1; {emit_bst_int(kv_cnt)}) else (Int.ofNat 0)")
    lines.append(f"private def {prefix}_wPC (t : ℕ × ℕ × ℕ) : ℤ := if Nat.beq (t.1 + t.2.1 + t.2.2) {M_target} then (let k := t.1 * {B} + t.2.1; {emit_bst_int(kv_pc)}) else (Int.ofNat 0)")
    lines.append(f"private def {prefix}_wQ (t : ℕ × ℕ × ℕ) (r : ℕ) : ℤ := if Nat.beq (t.1 + t.2.1 + t.2.2) {M_target} && Nat.ble r {R1} then (let k := (t.1 * {B} + t.2.1) * {B} + r; {emit_bst_int(kv_q)}) else (Int.ofNat 0)")
    lines.append(f"private def {prefix}_wC (t : ℕ × ℕ × ℕ) (r : ℕ) : ℤ := if Nat.beq (t.1 + t.2.1 + t.2.2) {M_target} && Nat.ble r {R1} then (let k := (t.1 * {B} + t.2.1) * {B} + r; {emit_bst_int(kv_c)}) else (Int.ofNat 0)\n")

    lines.append(f"private def {prefix}_sortedPencils : List (ℕ × ℕ × ℕ) :=")
    lines.append("  [" + ", ".join(f"({a}, {b}, {c})" for (a,b,c) in sorted(T_list)) + "]\n")

    return "\n".join(lines), fmt_z(yQ), fmt_z(yC), fmt_z(muX), (fmt_z(muForb) if muForb is not None else None), fmt_z(muZ), sorted(T_list)


def emit_row_tables_lean(name, R1, R2, valid_sorted_lines):
    rows_by_s = [[] for _ in range(R1 + 1)]
    srows_by_s = [[] for _ in range(R1 + 1)]
    for (a, b, c) in sorted(valid_sorted_lines):
        if c <= R2 and a + b + c <= R1:
            srows_by_s[a+b+c].append((a, b, c))
            for p in sorted({(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)}):
                rows_by_s[a+b+c].append(p)

    def emit_bst_list(kv_list):
        if not kv_list:
            return "[]"
        if len(kv_list) == 1:
            k0, v_str = kv_list[0]
            return f"(if Nat.beq s {k0} then {v_str} else [])"
        mid = len(kv_list) // 2
        k_mid = kv_list[mid][0]
        return f"(if Nat.ble (s + 1) {k_mid} then {emit_bst_list(kv_list[:mid])} else {emit_bst_list(kv_list[mid:])})"

    s_kv = [(s, "[" + ", ".join(f"({x}, {y}, {z})" for x,y,z in srows_by_s[s]) + "]") for s in range(R1 + 1) if srows_by_s[s]]
    r_kv = [(s, "[" + ", ".join(f"({x}, {y}, {z})" for x,y,z in rows_by_s[s]) + "]") for s in range(R1 + 1) if rows_by_s[s]]
    out = [
        f"private def {name}_sortedRows (s : ℕ) : List (ℕ × ℕ × ℕ) := {emit_bst_list(s_kv)}",
        f"private def {name}_rows (s : ℕ) : List (ℕ × ℕ × ℕ) := {emit_bst_list(r_kv)}\n",
    ]
    return "\n".join(out)


def emit_cap_witness_lean(n_dim, pts_strs):
    """Emit sorted base-3 index list + O(log L) Nat.ble BST membership function!"""
    N = 3 ** n_dim
    seen = set()
    idxs = []
    for s in pts_strs:
        assert len(s) == n_dim
        val = 0
        for i, ch in enumerate(s):
            val += int(ch) * (3 ** i)
        assert val < N and val not in seen, f"Duplicate/bad point {s}!"
        seen.add(val)
        idxs.append(val)
    idxs.sort()

    def bst_bool(arr):
        if not arr:
            return "false"
        if len(arr) == 1:
            return f"(Nat.beq k {arr[0]})"
        mid = len(arr) // 2
        return f"(if Nat.ble (k + 1) {arr[mid]} then {bst_bool(arr[:mid])} else {bst_bool(arr[mid:])})"

    fn_str = f"fun k => {bst_bool(idxs)}"
    list_str = "[" + ", ".join(str(v) for v in idxs) + "]"
    return fn_str, list_str, len(idxs)


if __name__ == "__main__":
    base = Path(__file__).parent
    lean_dir = base.parent / "cap-set-flag-lean4"
    lib_caps = base.parent / "leaps-in-bounds" / "certificates" / "cap-set"

    _, _, f3_clean, _ = pickle.loads((base / "clean_cache_dim_3.pkl").read_bytes())
    _, _, f4_clean, _ = pickle.loads((base / "clean_cache_dim_4.pkl").read_bytes())
    f3_triv = {(a,b,c) for c in range(5) for b in range(c+1) for a in range(b+1) if a+b+c <= 9}
    f4_triv = {(a,b,c) for c in range(10) for b in range(c+1) for a in range(b+1) if a+b+c <= 20}
    diff4 = sorted(f4_triv - f4_clean)
    forb19 = sorted({t for t in diff4 if sum(t) == 19})
    forb20 = sorted({t for t in diff4 if sum(t) == 20})

    c4_code, yQ4, yC4, muX4, _, muZ4, _ = exact_int_verify_and_format("cert4_21", 4, 21, 9, 4, f3_triv)
    f19_code, yQ19, yC19, muX19, muF19, muZ19, _ = exact_int_verify_and_format("cert4_f19", 4, 19, 9, 4, f3_clean, set(forb19))
    f20_code, yQ20, yC20, muX20, muF20, muZ20, _ = exact_int_verify_and_format("cert4_f20", 4, 20, 9, 4, f3_clean, set(forb20))
    c5_code, yQ5, yC5, muX5, _, muZ5, T5_list = exact_int_verify_and_format("cert5_46", 5, 46, 20, 9, f4_clean)

    # Emit 24 per-pencil `rfl` lemmas so the Lean 4 kernel clears `m_whnf_core_cache` after EVERY pencil (< 1 GB peak RAM!):
    p5_lemmas = []
    for idx_p, (pa, pb, pc) in enumerate(T5_list):
        p5_lemmas.append(
            f"private lemma cert5_p{idx_p} : checkGridsSymClamped 20 9 46 validLine4Clean "
            f"[({pa}, {pb}, {pc})] vl4Clean_sortedRows vl4Clean_rows {muZ5} "
            f"cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC = true := rfl"
        )
    p5_lemmas_str = "\n".join(p5_lemmas)
    p5_list_lit = "[" + ", ".join(f"({pa}, {pb}, {pc})" for (pa, pb, pc) in T5_list) + "]"
    p5_chain_expr = "rfl"
    for i in range(len(T5_list) - 1, -1, -1):
        p5_chain_expr = f"(checkGrids_cons cert5_p{i} {p5_chain_expr})"

    tbl3_triv = emit_row_tables_lean("vl3Triv", 9, 4, f3_triv)
    tbl3_clean = emit_row_tables_lean("vl3Clean", 9, 4, f3_clean)
    tbl4_clean = emit_row_tables_lean("vl4Clean", 20, 9, f4_clean)

    # Load lower-bound point sets for n = 1..6:
    pts1 = ["0", "1"]
    pts2 = ["00", "01", "10", "11"]
    pts3 = yaml.safe_load((lib_caps / "cap-set-3-lower-9.yml").read_text())["witness"]["data"].split()
    pts4 = yaml.safe_load((lib_caps / "cap-set-4-lower-20.yml").read_text())["witness"]["data"].split()
    pts5 = (lib_caps / "cap-set-5-lower-45.txt").read_text().split()
    pts6 = (lib_caps / "cap-set-6-lower-112.txt").read_text().split()

    masks = {}
    for nd, p_list in [(1, pts1), (2, pts2), (3, pts3), (4, pts4), (5, pts5), (6, pts6)]:
        masks[nd] = emit_cap_witness_lean(nd, p_list)

    def fmt_triple_eq(var_t, t):
        return f"(Nat.beq {var_t}.1 {t[0]} && Nat.beq {var_t}.2.1 {t[1]} && Nat.beq {var_t}.2.2 {t[2]})"

    forb19_match = "let t := sort3Fast a b c; " + " || ".join(fmt_triple_eq("t", t) for t in forb19)
    forb20_match = "let t := sort3Fast a b c; " + " || ".join(fmt_triple_eq("t", t) for t in forb20)

    lean_src = f"""module

public import CapSetFlag.GridSymmetry

/-!
# Unified Pure-Kernel Proofs of Exact Cap-Set Sizes `r(1)..r(5)` and Lower/Upper Bounds

Auto-generated by `emit_lean_exact_small_caps.py` (zero hand-transcribed constants).
Every theorem in this module compiles in the pure `Lean 4` kernel (`0 sorry`, `0 native_decide`,
depending solely on `[propext, Classical.choice, Quot.sound]`), establishing from a single
recursive Farkas hierarchy:
* `r(1) = 2` (`lowerBound_1`, `upperBound_1`),
* `r(2) = 4` (`lowerBound_2`, `upperBound_2`),
* `r(3) = 9` (`lowerBound_3`, `upperBound_3`),
* `r(4) = 20` (`lowerBound_4`, `upperBound_4` — zero manual paraboloid casework),
* `r(5) = 45` (`lowerBound_5`, `upperBound_5` — closing the open `Lean 4` target `cap-set-5 <= 45`),
* `r(6) ≥ 112` (`lowerBound_6`) and `r(6) ≤ 114` (`upperBound_6_1step`), plus conditional
  1-step inheritance `UpperBound 6 112 → UpperBound 7 292` (`upperBound_7_of_upperBound_6`).
-/

@[expose] public section

namespace CapSetFlag

open Finset

set_option maxHeartbeats 10000000
set_option maxRecDepth 200000

/-! ## Section 1: Symmetric Clamped Wrappers & Base-3 Witness Verification -/

/-- Base-3 encoding of `Point m` into `ℕ` (`< 3^m`) for `O(log L)` membership lookup. -/
def encodePoint : {{m : ℕ}} → Point m → ℕ
  | 0, _ => 0
  | _ + 1, x => (x 0).val + 3 * encodePoint (fun i => x i.succ)

/-- Inverse base-3 decoding of `k : ℕ` into `Point m`. -/
def decodePoint : {{m : ℕ}} → ℕ → Point m
  | 0, _, i => Fin.elim0 i
  | _ + 1, k, i => Fin.cases (k : ZMod 3) (fun j => decodePoint (k / 3) j) i

lemma encode_decode : ∀ {{m : ℕ}} {{k : ℕ}}, k < 3 ^ m → encodePoint (decodePoint (m := m) k) = k
  | 0, k, hk => by simp [encodePoint]; omega
  | m' + 1, k, hk => by
    simp only [encodePoint, decodePoint, Fin.cases_zero]
    have hsucc : (fun i : Fin m' =>
        Fin.cases (motive := fun _ => ZMod 3) (k : ZMod 3) (fun j : Fin m' => decodePoint (m := m') (k / 3) j) i.succ) =
        decodePoint (m := m') (k / 3) := by funext j; simp
    rw [hsucc, encode_decode (m := m') (by rw [pow_succ'] at hk; omega)]
    have hmod : ((k : ZMod 3)).val = k % 3 := ZMod.val_natCast (n := 3) k
    rw [hmod]
    omega

lemma nat_beq_false_of_ne {{a b : ℕ}} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.beq_eq.mp h') h

/-- Pure `ℕ` base-3 third-point index `encodePoint (-(x + y))` from `encodePoint x` and `encodePoint y`. -/
def thirdBase3 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m + 1, a, b => (6 - a % 3 - b % 3) % 3 + 3 * thirdBase3 m (a / 3) (b / 3)

lemma encode_neg_add : ∀ {{m : ℕ}} (x y : Point m),
    encodePoint (-(x + y)) = thirdBase3 m (encodePoint x) (encodePoint y)
  | 0, _, _ => rfl
  | m + 1, x, y => by
    simp only [encodePoint, thirdBase3]
    have hx0 : (x 0).val < 3 := ZMod.val_lt (x 0)
    have hy0 : (y 0).val < 3 := ZMod.val_lt (y 0)
    have hmod_x : ((x 0).val + 3 * encodePoint (fun i : Fin m => x i.succ)) % 3 = (x 0).val := by omega
    have hdiv_x : ((x 0).val + 3 * encodePoint (fun i : Fin m => x i.succ)) / 3 = encodePoint (fun i : Fin m => x i.succ) := by omega
    have hmod_y : ((y 0).val + 3 * encodePoint (fun i : Fin m => y i.succ)) % 3 = (y 0).val := by omega
    have hdiv_y : ((y 0).val + 3 * encodePoint (fun i : Fin m => y i.succ)) / 3 = encodePoint (fun i : Fin m => y i.succ) := by omega
    rw [hmod_x, hdiv_x, hmod_y, hdiv_y]
    have h0 : ((-(x + y)) 0).val = (6 - (x 0).val - (y 0).val) % 3 :=
      (by decide : ∀ u v : ZMod 3, (-(u + v)).val = (6 - u.val - v.val) % 3) (x 0) (y 0)
    have htail : (fun i : Fin m => (-(x + y)) i.succ) =
        -((fun i : Fin m => x i.succ) + (fun i : Fin m => y i.succ)) := rfl
    rw [h0, htail, encode_neg_add (fun i : Fin m => x i.succ) (fun i : Fin m => y i.succ)]

/-- Strict sortedness checker on `List ℕ` using `Nat.ble` (zero `Decidable` proof terms). -/
def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble (a + 1) b && isStrictSorted (b :: rest)

lemma strictSorted_imp_forall_gt : ∀ {{l : List ℕ}} {{a : ℕ}},
    isStrictSorted (a :: l) = true → ∀ x ∈ l, a < x
  | [], _, _, _, hx => by cases hx
  | b :: rest, a, hs, x, hx => by
    simp only [isStrictSorted, Bool.and_eq_true, Nat.ble_eq] at hs
    rcases List.mem_cons.mp hx with rfl | hrest
    · omega
    · exact Nat.lt_trans (by omega) (strictSorted_imp_forall_gt hs.2 x hrest)

lemma strictSorted_nodup : ∀ {{l : List ℕ}}, isStrictSorted l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, hs => by
    have hgt := strictSorted_imp_forall_gt hs
    simp only [isStrictSorted, Bool.and_eq_true, Nat.ble_eq] at hs
    refine List.nodup_cons.mpr ⟨fun hmem => Nat.lt_irrefl a (hgt a hmem), strictSorted_nodup hs.2⟩

theorem lowerBound_of_pts (m L : ℕ) (inSet : ℕ → Bool) (pts : List ℕ)
    (hlen : pts.length = L)
    (hsort : isStrictSorted pts = true)
    (hvalid : (pts.all fun k => Nat.ble (k + 1) (3 ^ m) && inSet k) = true)
    (hcap : (pts.all fun a => pts.all fun b =>
      if Nat.beq a b then true else !(inSet (thirdBase3 m a b))) = true) :
    LowerBound m L := by
  let s : Finset (Point m) := (pts.map (decodePoint (m := m))).toFinset
  have hvalid' : ∀ k ∈ pts, k < 3 ^ m ∧ inSet k = true := by
    intro k hk
    have h := (List.all_eq_true.mp hvalid) k hk
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨by omega, h.2⟩
  have hnodup_map : (pts.map (decodePoint (m := m))).Nodup := by
    rw [List.nodup_map_iff_inj_on (strictSorted_nodup hsort)]
    intro a ha b hb heq
    have ea := encode_decode (hvalid' a ha).1
    have eb := encode_decode (hvalid' b hb).1
    rw [← ea, ← eb, heq]
  have hcard : s.card = L := by
    dsimp [s]
    rw [List.toFinset_card_of_nodup hnodup_map, List.length_map, hlen]
  refine ⟨s, ?_, by omega⟩
  intro x hx y hy z hz hxy _ _ hsum
  dsimp [s] at hx hy hz
  rw [List.mem_toFinset, List.mem_map] at hx hy hz
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  rcases hz with ⟨c, hc, hcz⟩
  have hab : a ≠ b := fun e => hxy (by rw [e])
  have hz_eq : decodePoint (m := m) c = -(decodePoint a + decodePoint b) := by
    rw [hcz]
    funext i
    have hi := congrFun hsum i
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢
    exact (by decide : ∀ u v w : ZMod 3, u + v + w = 0 → w = -(u + v)) _ _ _ hi
  have hc_eq : c = thirdBase3 m a b := by
    calc c = encodePoint (decodePoint (m := m) c) := (encode_decode (hvalid' c hc).1).symm
      _ = encodePoint (-(decodePoint (m := m) a + decodePoint (m := m) b)) := by rw [hz_eq]
      _ = thirdBase3 m (encodePoint (decodePoint (m := m) a)) (encodePoint (decodePoint (m := m) b)) :=
            encode_neg_add _ _
      _ = thirdBase3 m a b := by rw [encode_decode (hvalid' a ha).1, encode_decode (hvalid' b hb).1]
  have h1 := (List.all_eq_true.mp hcap) a ha
  have h2 := (List.all_eq_true.mp h1) b hb
  have hbeq : Nat.beq a b = false := nat_beq_false_of_ne hab
  rw [hbeq] at h2
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at h2
  have hc_mask := (hvalid' c hc).2
  rw [hc_eq, h2] at hc_mask
  cases hc_mask

/-- Kernel-primitive `coupledHyperplaneVal` free of Mathlib `CommRing` / `HPow` dictionaries. -/
def coupledHyperplaneValFast (n : ℕ) (yQ yC : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (a0 a1 a2 : ℕ) : ℤ :=
  let T := sort3Fast a0 a1 a2
  let p3n := 3 ^ n
  let p3n1 := 3 ^ (n + 1)
  let d1 := Int.ofNat (p3n1 - 1)
  let d0 := Int.ofNat (p3n - 1)
  let q_sum := Int.ofNat (a0 * a0 + a1 * a1 + a2 * a2)
  let term0 := Int.mul d1 (wCnt T)
  let termPC := Int.mul (Int.mul d0 (Int.ofNat (a0 * a1 * a2))) (wPC T)
  let bq (a : ℕ) : ℤ := Int.ofNat ((p3n - 1) * a * a + 2 * p3n * a)
  let bc (a : ℕ) : ℤ := Int.mul 2 (Int.sub (Int.ofNat (p3n1 * a)) (Int.ofNat (a * a * a)))
  let cpl := Int.add
    (Int.add (Int.add term0 termPC)
             (Int.add (Int.mul (wQ T a0) (bq a0)) (Int.mul (wC T a0) (bc a0))))
    (Int.add (Int.add (Int.mul (wQ T a1) (bq a1)) (Int.mul (wC T a1) (bc a1)))
             (Int.add (Int.mul (wQ T a2) (bq a2)) (Int.mul (wC T a2) (bc a2))))
  Int.sub (Int.add (Int.mul yQ q_sum) (Int.mul yC (phi3Fast a0 a1 a2))) (Int.mul 12 cpl)

lemma coupledHyperplaneValFast_eq (n : ℕ) (yQ yC : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (a0 a1 a2 : ℕ) :
    coupledHyperplaneValFast n yQ yC wCnt wPC wQ wC a0 a1 a2 =
    coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a0 a1 a2 := by
  unfold coupledHyperplaneValFast coupledHyperplaneVal
  dsimp only
  rw [sort3Fast_eq, phi3Fast_eq]
  have h3n : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have h3n1 : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow (n + 1) 3 (by decide)
  change (yQ * Int.ofNat (a0 * a0 + a1 * a1 + a2 * a2) + yC * phi3 ↑a0 ↑a1 ↑a2) -
    12 * (((Int.ofNat (3 ^ (n + 1) - 1) * wCnt (sort3 a0 a1 a2) +
            Int.ofNat (3 ^ n - 1) * Int.ofNat (a0 * a1 * a2) * wPC (sort3 a0 a1 a2)) +
           (wQ (sort3 a0 a1 a2) a0 * Int.ofNat ((3 ^ n - 1) * a0 * a0 + 2 * 3 ^ n * a0) +
            wC (sort3 a0 a1 a2) a0 * (2 * (Int.ofNat (3 ^ (n + 1) * a0) - Int.ofNat (a0 * a0 * a0))))) +
          ((wQ (sort3 a0 a1 a2) a1 * Int.ofNat ((3 ^ n - 1) * a1 * a1 + 2 * 3 ^ n * a1) +
            wC (sort3 a0 a1 a2) a1 * (2 * (Int.ofNat (3 ^ (n + 1) * a1) - Int.ofNat (a1 * a1 * a1)))) +
           (wQ (sort3 a0 a1 a2) a2 * Int.ofNat ((3 ^ n - 1) * a2 * a2 + 2 * 3 ^ n * a2) +
            wC (sort3 a0 a1 a2) a2 * (2 * (Int.ofNat (3 ^ (n + 1) * a2) - Int.ofNat (a2 * a2 * a2)))))) = _
  simp only [Int.ofNat_eq_natCast]
  push_cast [h3n, h3n1]
  ring

lemma coupledHyperplaneVal_comm12 (n : ℕ) (yQ yC : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ) (a b c : ℕ) :
    coupledHyperplaneVal n yQ yC wCnt wPC wQ wC b a c =
    coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a b c := by
  unfold coupledHyperplaneVal; dsimp only; rw [sort3_comm12]; unfold phi3; ring

lemma coupledHyperplaneVal_comm23 (n : ℕ) (yQ yC : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ) (a b c : ℕ) :
    coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a c b =
    coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a b c := by
  unfold coupledHyperplaneVal; dsimp only; rw [sort3_comm23]; unfold phi3; ring

def checkCoupledClamped (n R₁ M : ℕ) (yQ yC muX : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ) : Bool :=
  (List.range (M / 3 + 1)).all fun x =>
    let yLo := natMax x (M - R₁ - x)
    let yHi := (M - x) / 2
    (List.range (yHi + 1 - yLo)).all fun d =>
      let y := yLo + d
      let z := M - x - y
      intBle muX (coupledHyperplaneValFast n yQ yC wCnt wPC wQ wC x y z)

lemma coupled_ge_of_checkCoupledClamped {{n R₁ M : ℕ}} {{yQ yC muX : ℤ}}
    {{wCnt wPC : ℕ × ℕ × ℕ → ℤ}} {{wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ}}
    (hcheck : checkCoupledClamped n R₁ M yQ yC muX wCnt wPC wQ wC = true) :
    ∀ a0 a1 a2 : Fin (R₁ + 1), a0.val + a1.val + a2.val = M →
      muX ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a0.val a1.val a2.val := by
  have hord : ∀ x y z : ℕ, x ≤ y → y ≤ z → z ≤ R₁ → x + y + z = M →
      muX ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC x y z := by
    intro x y z hxy hyz hzR hxyz
    unfold checkCoupledClamped at hcheck
    rw [List.all_eq_true] at hcheck
    have hx := hcheck x (List.mem_range.mpr (by omega))
    dsimp only at hx
    rw [natMax_eq, List.all_eq_true] at hx
    let yLo := max x (M - R₁ - x)
    have hd := hx (y - yLo) (List.mem_range.mpr (by dsimp [yLo]; omega))
    have hy_eq : yLo + (y - yLo) = y := by dsimp [yLo]; omega
    have hz_eq : M - x - y = z := by omega
    rw [hy_eq, hz_eq, intBle_eq_true_iff, coupledHyperplaneValFast_eq] at hd
    exact hd
  intro a0 a1 a2 hsum
  have ha0 : a0.val ≤ R₁ := Nat.lt_succ_iff.mp a0.isLt
  have ha1 : a1.val ≤ R₁ := Nat.lt_succ_iff.mp a1.isLt
  have ha2 : a2.val ≤ R₁ := Nat.lt_succ_iff.mp a2.isLt
  by_cases h01 : a0.val ≤ a1.val
  · by_cases h12 : a1.val ≤ a2.val
    · exact hord a0.val a1.val a2.val h01 h12 ha2 hsum
    · by_cases h02 : a0.val ≤ a2.val
      · rw [← coupledHyperplaneVal_comm23]; exact hord a0.val a2.val a1.val h02 (by omega) ha1 (by omega)
      · rw [← coupledHyperplaneVal_comm23, ← coupledHyperplaneVal_comm12]; exact hord a2.val a0.val a1.val (by omega) h01 ha1 (by omega)
  · by_cases h02 : a0.val ≤ a2.val
    · rw [← coupledHyperplaneVal_comm12]; exact hord a1.val a0.val a2.val (by omega) h02 ha2 (by omega)
    · by_cases h12 : a1.val ≤ a2.val
      · rw [← coupledHyperplaneVal_comm12, ← coupledHyperplaneVal_comm23]; exact hord a1.val a2.val a0.val h12 (by omega) ha0 (by omega)
      · rw [← coupledHyperplaneVal_comm12, ← coupledHyperplaneVal_comm23, ← coupledHyperplaneVal_comm12]; exact hord a2.val a1.val a0.val (by omega) (by omega) ha0 (by omega)

/-- Wrapper combining `codim2_flag_farkas_upperBound` with `gridDualVal_ge_of_checkGridsSymClamped`. -/
theorem codim2_flag_farkas_sym {{n R₁ R₂ M : ℕ}} (hM : 1 ≤ M)
    (hu₂ : UpperBound n R₂) (hu₁ : UpperBound (n + 1) R₁)
    (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧ validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧ validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (hsub : ∀ (s' : Finset (Point (n + 1))), IsCap s' →
      ∀ γ' : Point (n + 1), γ' ≠ 0 →
        validLine (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true)
    (hLineSum : ∀ c0 c1 c2 : Fin (R₂ + 1),
      validLine c0.val c1.val c2.val = true → c0.val + c1.val + c2.val ≤ R₁)
    (sortedPencils : List (ℕ × ℕ × ℕ))
    (sortedRowsBySum rowsBySum : ℕ → List (ℕ × ℕ × ℕ))
    (hSortedPencils : ∀ a0 a1 a2 : Fin (R₁ + 1),
      a0.val ≤ a1.val → a1.val ≤ a2.val → a0.val + a1.val + a2.val = M →
      (a0.val, a1.val, a2.val) ∈ sortedPencils)
    (hSortedRows : ∀ c0 c1 c2 : Fin (R₂ + 1),
      c0.val ≤ c1.val → c1.val ≤ c2.val → validLine c0.val c1.val c2.val = true →
      (c0.val, c1.val, c2.val) ∈ sortedRowsBySum (c0.val + c1.val + c2.val))
    (hRows : ∀ c0 c1 c2 : Fin (R₂ + 1),
      validLine c0.val c1.val c2.val = true →
      (c0.val, c1.val, c2.val) ∈ rowsBySum (c0.val + c1.val + c2.val))
    (yQ yC muX muZ : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (hX_check : checkCoupledClamped n R₁ M yQ yC muX wCnt wPC wQ wC = true)
    (hZ_check : checkGridsSymClamped R₁ R₂ M validLine sortedPencils sortedRowsBySum rowsBySum muZ wCnt wPC wQ wC = true)
    (hstrict :
      yQ * ((3 ^ (n + 1) - 1 : ℤ) * (M : ℤ) ^ 2 + 2 * (3 ^ (n + 1) : ℤ) * (M : ℤ)) +
      yC * (2 * ((3 ^ (n + 2) : ℤ) * (M : ℤ) - (M : ℤ) ^ 3)) <
      (3 ^ (n + 2) - 1 : ℤ) * muX +
      (3 ^ (n + 2) - 1 : ℤ) * (3 ^ (n + 2) - 3 : ℤ) * muZ) :
    UpperBound (n + 2) (M - 1) :=
  codim2_flag_farkas_upperBound hM hu₂ hu₁ validLine hsym hsub yQ yC muX muZ wCnt wPC wQ wC
    (coupled_ge_of_checkCoupledClamped hX_check)
    (gridDualVal_ge_of_checkGridsSymClamped validLine hsym hLineSum sortedPencils sortedRowsBySum
      rowsBySum hSortedPencils hSortedRows hRows muZ wCnt wPC wQ wC hZ_check)
    hstrict

/-! ## Section 2: Explicit Lower Bounds `r(1) ≥ 2 .. r(6) ≥ 112` -/

private def mask1 : ℕ → Bool := {masks[1][0]}
private def pts1 : List ℕ := {masks[1][1]}
private def mask2 : ℕ → Bool := {masks[2][0]}
private def pts2 : List ℕ := {masks[2][1]}
private def mask3 : ℕ → Bool := {masks[3][0]}
private def pts3 : List ℕ := {masks[3][1]}
private def mask4 : ℕ → Bool := {masks[4][0]}
private def pts4 : List ℕ := {masks[4][1]}
private def mask5 : ℕ → Bool := {masks[5][0]}
private def pts5 : List ℕ := {masks[5][1]}
private def mask6 : ℕ → Bool := {masks[6][0]}
private def pts6 : List ℕ := {masks[6][1]}

theorem lowerBound_1 : LowerBound 1 2 := lowerBound_of_pts 1 2 mask1 pts1 rfl rfl rfl rfl
theorem lowerBound_2 : LowerBound 2 4 := lowerBound_of_pts 2 4 mask2 pts2 rfl rfl rfl rfl
theorem lowerBound_3 : LowerBound 3 9 := lowerBound_of_pts 3 9 mask3 pts3 rfl rfl rfl rfl
theorem lowerBound_4 : LowerBound 4 20 := lowerBound_of_pts 4 20 mask4 pts4 rfl rfl rfl rfl
theorem lowerBound_5 : LowerBound 5 45 := lowerBound_of_pts 5 45 mask5 pts5 rfl rfl rfl rfl
theorem lowerBound_6 : LowerBound 6 112 := lowerBound_of_pts 6 112 mask6 pts6 rfl rfl rfl rfl

/-! ## Section 3: 1-Step Farkas Upper Bounds `r(0) ≤ 1`, `r(1) ≤ 2`, `r(2) ≤ 4`, `r(3) ≤ 9` -/

theorem upperBound_0 : UpperBound 0 1 := by
  intro s _
  calc s.card ≤ (univ : Finset (Point 0)).card := card_le_univ s
    _ = 1 := by simp

theorem upperBound_1 : UpperBound 1 2 :=
  hyperplane_farkas_upperBound (n := 0) (R := 1) (M := 3) (by decide) upperBound_0 (-1) 1 (-3) (by decide) (by decide)

theorem upperBound_2 : UpperBound 2 4 :=
  hyperplane_farkas_upperBound (n := 1) (R := 2) (M := 5) (by decide) upperBound_1 (-1) 1 (-11) (by decide) (by decide)

theorem upperBound_3 : UpperBound 3 9 :=
  hyperplane_farkas_upperBound (n := 2) (R := 4) (M := 10) (by decide) upperBound_2 (-1) 1 (-52) (by decide) (by decide)

/-! ## Section 4: Codimension-2 12-Line Flag Proof of `r(4) ≤ 20` -/

def validLine3Triv (a b c : ℕ) : Bool :=
  Nat.ble a 4 && Nat.ble b 4 && Nat.ble c 4 && Nat.ble (a + b + c) 9

lemma validLine3Triv_sym (a b c : ℕ) :
    validLine3Triv a b c = validLine3Triv a c b ∧
    validLine3Triv a b c = validLine3Triv b a c ∧
    validLine3Triv a b c = validLine3Triv b c a ∧
    validLine3Triv a b c = validLine3Triv c a b ∧
    validLine3Triv a b c = validLine3Triv c b a := by
  unfold validLine3Triv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Nat.ble_eq]; omega)

lemma validLine3Triv_holds (s' : Finset (Point 3)) (hs' : IsCap s')
    (γ' : Point 3) (hγ' : γ' ≠ 0) :
    validLine3Triv (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true := by
  unfold validLine3Triv
  simp only [Bool.and_eq_true, Nat.ble_eq]
  refine ⟨⟨⟨fiber_upperBound upperBound_2 hs' hγ' 0,
    fiber_upperBound upperBound_2 hs' hγ' 1⟩,
    fiber_upperBound upperBound_2 hs' hγ' 2⟩, ?_⟩
  rw [fiber_card_sum]
  exact upperBound_3 s' hs'

{tbl3_triv}
{c4_code}

theorem upperBound_4 : UpperBound 4 20 :=
  codim2_flag_farkas_sym (n := 2) (R₁ := 9) (R₂ := 4) (M := 21) (by decide)
    upperBound_2 upperBound_3 validLine3Triv validLine3Triv_sym validLine3Triv_holds
    (by decide) cert4_21_sortedPencils vl3Triv_sortedRows vl3Triv_rows
    (by decide) (by decide) (by decide)
    {yQ4} {yC4} {muX4} {muZ4} cert4_21_wCnt cert4_21_wPC cert4_21_wQ cert4_21_wC
    rfl rfl (by decide)

/-! ## Section 5: Recursive 2-Step Spectrum Pruning & Exact Proof of `r(5) ≤ 45` -/

/-- Exact hyperplane spectrum predicate on `3`-caps: excludes permutations of `(2, 3, 4)`. -/
def validLine3Clean (a b c : ℕ) : Bool :=
  validLine3Triv a b c && !(let t := sort3Fast a b c; Nat.beq t.1 2 && Nat.beq t.2.1 3 && Nat.beq t.2.2 4)

lemma sort3_sum (a b c : ℕ) : (sort3 a b c).1 + (sort3 a b c).2.1 + (sort3 a b c).2.2 = a + b + c := by
  unfold sort3
  split_ifs <;> dsimp only <;> omega

lemma validLine3Clean_sym (a b c : ℕ) :
    validLine3Clean a b c = validLine3Clean a c b ∧
    validLine3Clean a b c = validLine3Clean b a c ∧
    validLine3Clean a b c = validLine3Clean b c a ∧
    validLine3Clean a b c = validLine3Clean c a b ∧
    validLine3Clean a b c = validLine3Clean c b a := by
  have hs := validLine3Triv_sym a b c
  have s12 : sort3Fast b a c = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm12]
  have s23 : sort3Fast a c b = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm23]
  have s13 : sort3Fast c b a = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm13]
  have sbca : sort3Fast b c a = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm23, sort3_comm12]
  have scab : sort3Fast c a b = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm12, sort3_comm23]
  unfold validLine3Clean
  dsimp only
  exact ⟨by rw [hs.1, s23], by rw [hs.2.1, s12], by rw [hs.2.2.1, sbca],
         by rw [hs.2.2.2.1, scab], by rw [hs.2.2.2.2, s13]⟩

/-- No `3`-cap has a `(2, 3, 4)` hyperplane partition (`9 Q + C = 243` on `(1,4,4)` and `(3,3,3)`,
whereas `9 Q + C = 261` on `(2,3,4)`). -/
lemma validLine3Clean_holds (s' : Finset (Point 3)) (hs' : IsCap s')
    (γ' : Point 3) (hγ' : γ' ≠ 0) :
    validLine3Clean (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true := by
  have htriv := validLine3Triv_holds s' hs' γ' hγ'
  unfold validLine3Clean
  rw [htriv, Bool.true_and]
  by_contra hbad
  have hbad_eq : sort3 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = (2, 3, 4) := by
    dsimp only at hbad
    rw [sort3Fast_eq] at hbad
    have hb2 : (Nat.beq (sort3 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card).1 2 &&
        Nat.beq (sort3 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card).2.1 3 &&
        Nat.beq (sort3 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card).2.2 4) = true := by
      revert hbad
      cases (Nat.beq (sort3 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card).1 2 &&
        Nat.beq (sort3 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card).2.1 3 &&
        Nat.beq (sort3 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card).2.2 4) <;> simp
    simp only [Bool.and_eq_true, Nat.beq_eq] at hb2
    exact Prod.ext hb2.1.1 (Prod.ext hb2.1.2 hb2.2)
  have hcard9 : s'.card = 9 := by
    have hsum := fiber_card_sum s' γ'
    have hss := sort3_sum (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card
    rw [hbad_eq] at hss
    dsimp only at hss
    omega
  let D := univ.erase (0 : Point 3)
  let W (α : Point 3) : ℤ :=
    9 * (fiberZ s' α 0 ^ 2 + fiberZ s' α 1 ^ 2 + fiberZ s' α 2 ^ 2) +
    phi3 (fiberZ s' α 0) (fiberZ s' α 1) (fiberZ s' α 2)
  have hge : ∀ α ∈ D, (243 : ℤ) ≤ W α := by
    intro α hα
    have hα0 := (mem_erase.mp hα).1
    let f0 : Fin 5 := ⟨(fiber s' α 0).card, Nat.lt_succ_of_le (fiber_upperBound upperBound_2 hs' hα0 0)⟩
    let f1 : Fin 5 := ⟨(fiber s' α 1).card, Nat.lt_succ_of_le (fiber_upperBound upperBound_2 hs' hα0 1)⟩
    let f2 : Fin 5 := ⟨(fiber s' α 2).card, Nat.lt_succ_of_le (fiber_upperBound upperBound_2 hs' hα0 2)⟩
    have hf : f0.val + f1.val + f2.val = 9 := (fiber_card_sum s' α).trans hcard9
    exact (by decide : ∀ a0 a1 a2 : Fin 5, a0.val + a1.val + a2.val = 9 →
      (243 : ℤ) ≤ 9 * ((a0.val : ℤ)^2 + (a1.val : ℤ)^2 + (a2.val : ℤ)^2) +
        phi3 (a0.val : ℤ) (a1.val : ℤ) (a2.val : ℤ)) f0 f1 f2 hf
  have hstrict_γ : (261 : ℤ) ≤ W γ' := by
    let f0 : Fin 5 := ⟨(fiber s' γ' 0).card, Nat.lt_succ_of_le (fiber_upperBound upperBound_2 hs' hγ' 0)⟩
    let f1 : Fin 5 := ⟨(fiber s' γ' 1).card, Nat.lt_succ_of_le (fiber_upperBound upperBound_2 hs' hγ' 1)⟩
    let f2 : Fin 5 := ⟨(fiber s' γ' 2).card, Nat.lt_succ_of_le (fiber_upperBound upperBound_2 hs' hγ' 2)⟩
    exact (by decide : ∀ a0 a1 a2 : Fin 5, sort3 a0.val a1.val a2.val = (2, 3, 4) →
      (261 : ℤ) ≤ 9 * ((a0.val : ℤ)^2 + (a1.val : ℤ)^2 + (a2.val : ℤ)^2) +
        phi3 (a0.val : ℤ) (a1.val : ℤ) (a2.val : ℤ)) f0 f1 f2 hbad_eq
  have hmem : γ' ∈ D := mem_erase.mpr ⟨hγ', mem_univ _⟩
  have hsplit := add_sum_erase D W hmem
  have herase_card : ((D.erase γ').card : ℤ) = 25 := by
    have hc : (D.erase γ').card = 25 := by
      rw [card_erase_of_mem hmem]
      decide
    exact_mod_cast hc
  have hrest : 25 * 243 ≤ ∑ α ∈ D.erase γ', W α := by
    rw [← herase_card, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun α hα => hge α (mem_erase.mp hα).2
  have htot : ∑ α ∈ D, W α = 6318 := by
    dsimp [W, D]
    rw [sum_add_distrib, ← mul_sum, hyperplane_quadratic_sum s', hyperplane_cubic_sum hs', hcard9]
    norm_num
  omega

{tbl3_clean}
{f19_code}
{f20_code}

def forb4_19 (a b c : ℕ) : Bool := {forb19_match}
def forb4_20 (a b c : ℕ) : Bool := {forb20_match}

lemma forb4_19_swap (a b c : ℕ) : forb4_19 a b c = forb4_19 a c b := by
  unfold forb4_19; dsimp only; rw [sort3Fast_eq, sort3Fast_eq, sort3_comm23]

lemma forb4_20_swap (a b c : ℕ) : forb4_20 a b c = forb4_20 a c b := by
  unfold forb4_20; dsimp only; rw [sort3Fast_eq, sort3Fast_eq, sort3_comm23]

lemma forb4_19_sym12 (a b c : ℕ) : forb4_19 b a c = forb4_19 a b c := by
  unfold forb4_19; dsimp only; rw [sort3Fast_eq, sort3Fast_eq, sort3_comm12]

lemma forb4_20_sym12 (a b c : ℕ) : forb4_20 b a c = forb4_20 a b c := by
  unfold forb4_20; dsimp only; rw [sort3Fast_eq, sort3Fast_eq, sort3_comm12]

def checkCoupledForbClamped (n R₁ M : ℕ) (forbidden : ℕ → ℕ → ℕ → Bool) (yQ yC muX muForb : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ) : Bool :=
  (List.range (M / 3 + 1)).all fun x =>
    let yLo := natMax x (M - R₁ - x)
    let yHi := (M - x) / 2
    (List.range (yHi + 1 - yLo)).all fun d =>
      let y := yLo + d
      let z := M - x - y
      let v := coupledHyperplaneValFast n yQ yC wCnt wPC wQ wC x y z
      intBle muX v && (!(forbidden x y z) || intBle muForb v)

lemma coupled_forb_of_check {{n R₁ M : ℕ}} {{forbidden : ℕ → ℕ → ℕ → Bool}}
    (hf12 : ∀ a b c : ℕ, forbidden b a c = forbidden a b c)
    (hf23 : ∀ a b c : ℕ, forbidden a b c = forbidden a c b)
    {{yQ yC muX muForb : ℤ}} {{wCnt wPC : ℕ × ℕ × ℕ → ℤ}} {{wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ}}
    (hcheck : checkCoupledForbClamped n R₁ M forbidden yQ yC muX muForb wCnt wPC wQ wC = true) :
    ∀ a0 a1 a2 : Fin (R₁ + 1), a0.val + a1.val + a2.val = M →
      muX ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a0.val a1.val a2.val ∧
      (forbidden a0.val a1.val a2.val = false ∨
       muForb ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a0.val a1.val a2.val) := by
  have hord : ∀ x y z : ℕ, x ≤ y → y ≤ z → z ≤ R₁ → x + y + z = M →
      muX ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC x y z ∧
      (forbidden x y z = false ∨ muForb ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC x y z) := by
    intro x y z hxy hyz hzR hxyz
    unfold checkCoupledForbClamped at hcheck
    rw [List.all_eq_true] at hcheck
    have hx := hcheck x (List.mem_range.mpr (by omega))
    dsimp only at hx
    rw [natMax_eq, List.all_eq_true] at hx
    let yLo := max x (M - R₁ - x)
    have hd := hx (y - yLo) (List.mem_range.mpr (by dsimp [yLo]; omega))
    have hy_eq : yLo + (y - yLo) = y := by dsimp [yLo]; omega
    have hz_eq : M - x - y = z := by omega
    rw [hy_eq, hz_eq] at hd
    simp only [Bool.and_eq_true, Bool.or_eq_true, intBle_eq_true_iff, coupledHyperplaneValFast_eq] at hd
    refine ⟨hd.1, ?_⟩
    rcases hd.2 with hnot | hmf
    · left; revert hnot; cases forbidden x y z <;> simp
    · right; exact hmf
  intro a0 a1 a2 hsum
  have ha0 : a0.val ≤ R₁ := Nat.lt_succ_iff.mp a0.isLt
  have ha1 : a1.val ≤ R₁ := Nat.lt_succ_iff.mp a1.isLt
  have ha2 : a2.val ≤ R₁ := Nat.lt_succ_iff.mp a2.isLt
  by_cases h01 : a0.val ≤ a1.val
  · by_cases h12 : a1.val ≤ a2.val
    · exact hord a0.val a1.val a2.val h01 h12 ha2 hsum
    · by_cases h02 : a0.val ≤ a2.val
      · rw [← coupledHyperplaneVal_comm23, hf23]; exact hord a0.val a2.val a1.val h02 (by omega) ha1 (by omega)
      · rw [← coupledHyperplaneVal_comm23, ← coupledHyperplaneVal_comm12, hf23, ← hf12]
        exact hord a2.val a0.val a1.val (by omega) h01 ha1 (by omega)
  · by_cases h02 : a0.val ≤ a2.val
    · rw [← coupledHyperplaneVal_comm12, ← hf12]; exact hord a1.val a0.val a2.val (by omega) h02 ha2 (by omega)
    · by_cases h12 : a1.val ≤ a2.val
      · rw [← coupledHyperplaneVal_comm12, ← coupledHyperplaneVal_comm23, ← hf12, hf23]
        exact hord a1.val a2.val a0.val h12 (by omega) ha0 (by omega)
      · rw [← coupledHyperplaneVal_comm12, ← coupledHyperplaneVal_comm23, ← coupledHyperplaneVal_comm12, ← hf12, hf23, ← hf12]
        exact hord a2.val a1.val a0.val (by omega) (by omega) ha0 (by omega)

/-- Symmetric clamped wrapper for `codim2_exclude_hyperplane_set`. -/
lemma exclude_via_sym {{n R₁ R₂ M : ℕ}}
    (hu₂ : UpperBound n R₂) (hu₁ : UpperBound (n + 1) R₁)
    (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧ validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧ validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (hsub : ∀ (s' : Finset (Point (n + 1))), IsCap s' →
      ∀ γ' : Point (n + 1), γ' ≠ 0 →
        validLine (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true)
    (forbidden : ℕ → ℕ → ℕ → Bool)
    (hforb_swap : ∀ a b c : ℕ, forbidden a b c = forbidden a c b)
    (hLineSum : ∀ c0 c1 c2 : Fin (R₂ + 1),
      validLine c0.val c1.val c2.val = true → c0.val + c1.val + c2.val ≤ R₁)
    (sortedPencils : List (ℕ × ℕ × ℕ))
    (sortedRowsBySum rowsBySum : ℕ → List (ℕ × ℕ × ℕ))
    (hSortedPencils : ∀ a0 a1 a2 : Fin (R₁ + 1),
      a0.val ≤ a1.val → a1.val ≤ a2.val → a0.val + a1.val + a2.val = M →
      (a0.val, a1.val, a2.val) ∈ sortedPencils)
    (hSortedRows : ∀ c0 c1 c2 : Fin (R₂ + 1),
      c0.val ≤ c1.val → c1.val ≤ c2.val → validLine c0.val c1.val c2.val = true →
      (c0.val, c1.val, c2.val) ∈ sortedRowsBySum (c0.val + c1.val + c2.val))
    (hRows : ∀ c0 c1 c2 : Fin (R₂ + 1),
      validLine c0.val c1.val c2.val = true →
      (c0.val, c1.val, c2.val) ∈ rowsBySum (c0.val + c1.val + c2.val))
    (yQ yC muX muForb muZ : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (hX : ∀ a0 a1 a2 : Fin (R₁ + 1),
      a0.val + a1.val + a2.val = M →
      muX ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a0.val a1.val a2.val ∧
      (forbidden a0.val a1.val a2.val = false ∨
       muForb ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a0.val a1.val a2.val))
    (hZ_check : checkGridsSymClamped R₁ R₂ M validLine sortedPencils sortedRowsBySum rowsBySum muZ wCnt wPC wQ wC = true)
    (hstrict :
      yQ * ((3 ^ (n + 1) - 1 : ℤ) * (M : ℤ) ^ 2 + 2 * (3 ^ (n + 1) : ℤ) * (M : ℤ)) +
      yC * (2 * ((3 ^ (n + 2) : ℤ) * (M : ℤ) - (M : ℤ) ^ 3)) <
      2 * muForb + (3 ^ (n + 2) - 3 : ℤ) * muX +
      (3 ^ (n + 2) - 1 : ℤ) * (3 ^ (n + 2) - 3 : ℤ) * muZ) :
    ∀ (s : Finset (Point (n + 2))), IsCap s → s.card = M →
      ∀ γ₀ : Point (n + 2), γ₀ ≠ 0 →
        forbidden (fiber s γ₀ 0).card (fiber s γ₀ 1).card (fiber s γ₀ 2).card = false := by
  intro s hs hcard γ₀ hγ₀
  by_contra hnot
  have hforb0 := Bool.eq_true_of_not_eq_false hnot
  let D₁ := univ.erase (0 : Point (n + 2))
  let D₂ := indepPairs (n + 2)
  let V (α : Point (n + 2)) : ℤ :=
    coupledHyperplaneVal n yQ yC wCnt wPC wQ wC (fiber s α 0).card (fiber s α 1).card (fiber s α 2).card
  have hV_all : ∀ α ∈ D₁, muX ≤ V α ∧
      (forbidden (fiber s α 0).card (fiber s α 1).card (fiber s α 2).card = false ∨ muForb ≤ V α) := by
    intro α hα; have hα0 := (mem_erase.mp hα).1
    exact hX ⟨_, Nat.lt_succ_of_le (fiber_upperBound hu₁ hs hα0 0)⟩
             ⟨_, Nat.lt_succ_of_le (fiber_upperBound hu₁ hs hα0 1)⟩
             ⟨_, Nat.lt_succ_of_le (fiber_upperBound hu₁ hs hα0 2)⟩
             ((fiber_card_sum s α).trans hcard)
  have hγ₀_mem : γ₀ ∈ D₁ := mem_erase.mpr ⟨hγ₀, mem_univ _⟩
  have h2γ_mem : γ₀ + γ₀ ∈ D₁.erase γ₀ :=
    mem_erase.mpr ⟨point_double_ne_self hγ₀, mem_erase.mpr ⟨point_double_ne_zero hγ₀, mem_univ _⟩⟩
  have hforb2 : forbidden (fiber s (γ₀ + γ₀) 0).card (fiber s (γ₀ + γ₀) 1).card (fiber s (γ₀ + γ₀) 2).card = true := by
    rw [fiber_double_zero, fiber_double_one, fiber_double_two, ← hforb_swap]; exact hforb0
  have hV1 : muForb ≤ V γ₀ := by
    rcases (hV_all γ₀ hγ₀_mem).2 with hf | hm
    · rw [hforb0] at hf; cases hf
    · exact hm
  have hV2 : muForb ≤ V (γ₀ + γ₀) := by
    rcases (hV_all (γ₀ + γ₀) (mem_erase.mp h2γ_mem).2).2 with hf | hm
    · rw [hforb2] at hf; cases hf
    · exact hm
  let R_set := (D₁.erase γ₀).erase (γ₀ + γ₀)
  have hsum_split : ∑ α ∈ D₁, V α = V γ₀ + V (γ₀ + γ₀) + ∑ α ∈ R_set, V α := by
    have s1 := add_sum_erase D₁ V hγ₀_mem; have s2 := add_sum_erase (D₁.erase γ₀) V h2γ_mem; dsimp [R_set]; omega
  have hR_card : (R_set.card : ℤ) = 3 ^ (n + 2) - 3 := (cast_card_extDuals n hγ₀).trans (by ring)
  have hR_ge : (3 ^ (n + 2) - 3 : ℤ) * muX ≤ ∑ α ∈ R_set, V α := by
    rw [← hR_card, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun α hα => (hV_all α (mem_erase.mp (mem_erase.mp hα).2).2).1
  have hsumX : 2 * muForb + (3 ^ (n + 2) - 3 : ℤ) * muX ≤ ∑ α ∈ D₁, V α := by rw [hsum_split]; omega
  have hZ_pt := gridDualVal_ge_of_checkGridsSymClamped validLine hsym hLineSum sortedPencils
    sortedRowsBySum rowsBySum hSortedPencils hSortedRows hRows muZ wCnt wPC wQ wC hZ_check
  have hcell_le {{α β : Point (n + 2)}} (hind : IsIndepPair α β) (i j : ZMod 3) :
      (cell s α β i j).card ≤ R₂ := by
    let bnd (a b c : ℕ) : Bool := decide (a ≤ R₂ ∧ b ≤ R₂ ∧ c ≤ R₂)
    have hsym_b : ∀ a b c : ℕ, bnd a b c = bnd a c b ∧ bnd a b c = bnd b a c ∧ bnd a b c = bnd b c a ∧
        bnd a b c = bnd c a b ∧ bnd a b c = bnd c b a := by intro a b c; simp only [bnd, decide_eq_decide]; tauto
    have hsub_b : ∀ (s' : Finset (Point (n + 1))), IsCap s' → ∀ γ' : Point (n + 1), γ' ≠ 0 →
        bnd (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true := fun s' hs' γ' hγ' => by
      simp only [bnd, decide_eq_true_eq]
      exact ⟨fiber_upperBound hu₂ hs' hγ' 0, fiber_upperBound hu₂ hs' hγ' 1, fiber_upperBound hu₂ hs' hγ' 2⟩
    have hrow := row_inherits_subcap_predicate bnd hsym_b hsub_b hs hind i
    simp only [bnd, decide_eq_true_eq] at hrow
    rcases (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2) j with rfl | rfl | rfl
    · exact hrow.1
    · exact hrow.2.1
    · exact hrow.2.2
  have hsumZ : (D₂.card : ℤ) * muZ ≤
      ∑ p ∈ D₂, gridDualVal wCnt wPC wQ wC
        (cell s p.1 p.2 0 0).card (cell s p.1 p.2 0 1).card (cell s p.1 p.2 0 2).card
        (cell s p.1 p.2 1 0).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 1 2).card
        (cell s p.1 p.2 2 0).card (cell s p.1 p.2 2 1).card (cell s p.1 p.2 2 2).card := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun ⟨α, β⟩ hp => ?_
    have hind : IsIndepPair α β := (mem_filter.mp hp).2
    have h12 : all12LinesValid validLine
        (cell s α β 0 0).card (cell s α β 0 1).card (cell s α β 0 2).card
        (cell s α β 1 0).card (cell s α β 1 1).card (cell s α β 1 2).card
        (cell s α β 2 0).card (cell s α β 2 1).card (cell s α β 2 2).card = true := by
      unfold all12LinesValid
      have r0 := row_inherits_subcap_predicate validLine hsym hsub hs hind 0
      have r1 := row_inherits_subcap_predicate validLine hsym hsub hs hind 1
      have r2 := row_inherits_subcap_predicate validLine hsym hsub hs hind 2
      have k0 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_swap hind) 0
      have k1 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_swap hind) 1
      have k2 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_swap hind) 2
      simp only [cell_swap] at k0 k1 k2
      have d0 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear hind) 0
      have d1 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear hind) 1
      have d2 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear hind) 2
      simp only [cell_shear,
        show (0 : ZMod 3) - 0 = 0 by decide, show (0 : ZMod 3) - 1 = 2 by decide, show (0 : ZMod 3) - 2 = 1 by decide,
        show (1 : ZMod 3) - 0 = 1 by decide, show (1 : ZMod 3) - 1 = 0 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
        show (2 : ZMod 3) - 0 = 2 by decide, show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) - 2 = 0 by decide] at d0 d1 d2
      have g0 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear2 hind) 0
      have g1 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear2 hind) 1
      have g2 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_shear2 hind) 2
      simp only [cell_shear2,
        show (0 : ZMod 3) + 0 = 0 by decide, show (0 : ZMod 3) + 1 = 1 by decide, show (0 : ZMod 3) + 2 = 2 by decide,
        show (1 : ZMod 3) + 0 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3) + 2 = 0 by decide,
        show (2 : ZMod 3) + 0 = 2 by decide, show (2 : ZMod 3) + 1 = 0 by decide, show (2 : ZMod 3) + 2 = 1 by decide] at g0 g1 g2
      simp [r0, r1, r2, k0, k1, k2, d0, d1, d2, g0, g1, g2]
    exact hZ_pt ⟨_, Nat.lt_succ_of_le (hcell_le hind 0 0)⟩ ⟨_, Nat.lt_succ_of_le (hcell_le hind 0 1)⟩
      ⟨_, Nat.lt_succ_of_le (hcell_le hind 0 2)⟩ ⟨_, Nat.lt_succ_of_le (hcell_le hind 1 0)⟩
      ⟨_, Nat.lt_succ_of_le (hcell_le hind 1 1)⟩ ⟨_, Nat.lt_succ_of_le (hcell_le hind 1 2)⟩
      ⟨_, Nat.lt_succ_of_le (hcell_le hind 2 0)⟩ ⟨_, Nat.lt_succ_of_le (hcell_le hind 2 1)⟩
      ⟨_, Nat.lt_succ_of_le (hcell_le hind 2 2)⟩ ((cell_grid_sum s α β).trans hcard) h12
  let P0 (α β : Point (n + 2)) : ℤ :=
    pencilDualVal wCnt wPC wQ wC
      (cell s α β 0 0).card (cell s α β 0 1).card (cell s α β 0 2).card
      (cell s α β 1 0).card (cell s α β 1 1).card (cell s α β 1 2).card
      (cell s α β 2 0).card (cell s α β 2 1).card (cell s α β 2 2).card
  have hp1_eq : ∀ p ∈ D₂, pencilDualVal wCnt wPC wQ wC
      (cell s p.1 p.2 0 0).card (cell s p.1 p.2 1 0).card (cell s p.1 p.2 2 0).card
      (cell s p.1 p.2 0 1).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 2 1).card
      (cell s p.1 p.2 0 2).card (cell s p.1 p.2 1 2).card (cell s p.1 p.2 2 2).card = P0 p.2 p.1 := by
    intro ⟨α, β⟩ _; dsimp [P0]; simp only [cell_swap]
  have hp2_eq : ∀ p ∈ D₂, pencilDualVal wCnt wPC wQ wC
      (cell s p.1 p.2 0 0).card (cell s p.1 p.2 2 1).card (cell s p.1 p.2 1 2).card
      (cell s p.1 p.2 1 0).card (cell s p.1 p.2 0 1).card (cell s p.1 p.2 2 2).card
      (cell s p.1 p.2 2 0).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 0 2).card = P0 (p.1 + p.2) p.2 := by
    intro ⟨α, β⟩ _; dsimp [P0]
    simp only [cell_shear,
      show (0 : ZMod 3) - 0 = 0 by decide, show (0 : ZMod 3) - 1 = 2 by decide, show (0 : ZMod 3) - 2 = 1 by decide,
      show (1 : ZMod 3) - 0 = 1 by decide, show (1 : ZMod 3) - 1 = 0 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
      show (2 : ZMod 3) - 0 = 2 by decide, show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) - 2 = 0 by decide]
  have hp3_eq : ∀ p ∈ D₂, pencilDualVal wCnt wPC wQ wC
      (cell s p.1 p.2 0 0).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 2 2).card
      (cell s p.1 p.2 1 0).card (cell s p.1 p.2 2 1).card (cell s p.1 p.2 0 2).card
      (cell s p.1 p.2 2 0).card (cell s p.1 p.2 0 1).card (cell s p.1 p.2 1 2).card = P0 (p.1 + (p.2 + p.2)) p.2 := by
    intro ⟨α, β⟩ _; dsimp [P0]
    simp only [cell_shear2,
      show (0 : ZMod 3) + 0 = 0 by decide, show (0 : ZMod 3) + 1 = 1 by decide, show (0 : ZMod 3) + 2 = 2 by decide,
      show (1 : ZMod 3) + 0 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3) + 2 = 0 by decide,
      show (2 : ZMod 3) + 0 = 2 by decide, show (2 : ZMod 3) + 1 = 0 by decide, show (2 : ZMod 3) + 2 = 1 by decide]
  have hZ_total : ∑ p ∈ D₂, gridDualVal wCnt wPC wQ wC
      (cell s p.1 p.2 0 0).card (cell s p.1 p.2 0 1).card (cell s p.1 p.2 0 2).card
      (cell s p.1 p.2 1 0).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 1 2).card
      (cell s p.1 p.2 2 0).card (cell s p.1 p.2 2 1).card (cell s p.1 p.2 2 2).card =
      4 * ∑ α ∈ D₁, ∑ β ∈ extDuals α, P0 α β := by
    unfold gridDualVal; simp only [sum_add_distrib]
    rw [sum_congr rfl hp1_eq, sum_congr rfl hp2_eq, sum_congr rfl hp3_eq]
    dsimp [D₂]; rw [sum_indepPairs_swap P0, sum_indepPairs_shear P0, sum_indepPairs_shear2 P0, sum_indepPairs P0]
    dsimp [D₁]; ring
  have hcancel : (∑ α ∈ D₁, V α) + (4 * ∑ α ∈ D₁, ∑ β ∈ extDuals α, P0 α β) =
      yQ * ((3 ^ (n + 1) - 1 : ℤ) * (M : ℤ) ^ 2 + 2 * (3 ^ (n + 1) : ℤ) * (M : ℤ)) +
      yC * (2 * ((3 ^ (n + 2) : ℤ) * (M : ℤ) - (M : ℤ) ^ 3)) := by
    rw [mul_sum, ← sum_add_distrib]
    have hterm : ∀ α ∈ D₁, V α + 4 * ∑ β ∈ extDuals α, P0 α β =
        yQ * (fiberZ s α 0 ^ 2 + fiberZ s α 1 ^ 2 + fiberZ s α 2 ^ 2) +
        yC * phi3 (fiberZ s α 0) (fiberZ s α 1) (fiberZ s α 2) := by
      intro α hα; dsimp [V, P0]
      rw [sum_extDuals_pencilDualVal hs wCnt wPC wQ wC (mem_erase.mp hα).1]
      unfold coupledHyperplaneVal fiberZ; ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum]
    dsimp [D₁]; rw [hyperplane_quadratic_sum s, hyperplane_cubic_sum hs, hcard]
  have hcomb := add_le_add hsumX hsumZ
  rw [hZ_total, hcancel] at hcomb
  dsimp [D₂] at hcomb
  rw [cast_card_indepPairs n] at hcomb
  omega

lemma no_forb4_19 : ∀ (s : Finset (Point 4)), IsCap s → s.card = 19 →
    ∀ γ₀ : Point 4, γ₀ ≠ 0 →
      forb4_19 (fiber s γ₀ 0).card (fiber s γ₀ 1).card (fiber s γ₀ 2).card = false :=
  exclude_via_sym (n := 2) (R₁ := 9) (R₂ := 4) (M := 19)
    upperBound_2 upperBound_3 validLine3Clean validLine3Clean_sym validLine3Clean_holds
    forb4_19 forb4_19_swap (by decide) cert4_f19_sortedPencils vl3Clean_sortedRows vl3Clean_rows
    (by decide) (by decide) (by decide)
    {yQ19} {yC19} {muX19} {muF19} {muZ19}
    cert4_f19_wCnt cert4_f19_wPC cert4_f19_wQ cert4_f19_wC
    (coupled_forb_of_check forb4_19_sym12 forb4_19_swap rfl) rfl (by decide)

lemma no_forb4_20 : ∀ (s : Finset (Point 4)), IsCap s → s.card = 20 →
    ∀ γ₀ : Point 4, γ₀ ≠ 0 →
      forb4_20 (fiber s γ₀ 0).card (fiber s γ₀ 1).card (fiber s γ₀ 2).card = false :=
  exclude_via_sym (n := 2) (R₁ := 9) (R₂ := 4) (M := 20)
    upperBound_2 upperBound_3 validLine3Clean validLine3Clean_sym validLine3Clean_holds
    forb4_20 forb4_20_swap (by decide) cert4_f20_sortedPencils vl3Clean_sortedRows vl3Clean_rows
    (by decide) (by decide) (by decide)
    {yQ20} {yC20} {muX20} {muF20} {muZ20}
    cert4_f20_wCnt cert4_f20_wPC cert4_f20_wQ cert4_f20_wC
    (coupled_forb_of_check forb4_20_sym12 forb4_20_swap rfl) rfl (by decide)

def validLine4Clean (a b c : ℕ) : Bool :=
  Nat.ble a 9 && Nat.ble b 9 && Nat.ble c 9 && Nat.ble (a + b + c) 20 &&
  !(Nat.beq (a + b + c) 19 && forb4_19 a b c) &&
  !(Nat.beq (a + b + c) 20 && forb4_20 a b c)

lemma validLine4Clean_sym (a b c : ℕ) :
    validLine4Clean a b c = validLine4Clean a c b ∧
    validLine4Clean a b c = validLine4Clean b a c ∧
    validLine4Clean a b c = validLine4Clean b c a ∧
    validLine4Clean a b c = validLine4Clean c a b ∧
    validLine4Clean a b c = validLine4Clean c b a := by
  have s12 : sort3Fast b a c = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm12]
  have s23 : sort3Fast a c b = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm23]
  have s13 : sort3Fast c b a = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm13]
  have sbca : sort3Fast b c a = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm23, sort3_comm12]
  have scab : sort3Fast c a b = sort3Fast a b c := by rw [sort3Fast_eq, sort3Fast_eq, sort3_comm12, sort3_comm23]
  unfold validLine4Clean forb4_19 forb4_20
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e1 : a + c + b = a + b + c := by omega
    have d1 : (Nat.ble a 9 && Nat.ble c 9 && Nat.ble b 9 && Nat.ble (a + c + b) 20) =
              (Nat.ble a 9 && Nat.ble b 9 && Nat.ble c 9 && Nat.ble (a + b + c) 20) := by
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    rw [d1, e1, s23]
  · have e1 : b + a + c = a + b + c := by omega
    have d1 : (Nat.ble b 9 && Nat.ble a 9 && Nat.ble c 9 && Nat.ble (b + a + c) 20) =
              (Nat.ble a 9 && Nat.ble b 9 && Nat.ble c 9 && Nat.ble (a + b + c) 20) := by
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    rw [d1, e1, s12]
  · have e1 : b + c + a = a + b + c := by omega
    have d1 : (Nat.ble b 9 && Nat.ble c 9 && Nat.ble a 9 && Nat.ble (b + c + a) 20) =
              (Nat.ble a 9 && Nat.ble b 9 && Nat.ble c 9 && Nat.ble (a + b + c) 20) := by
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    rw [d1, e1, sbca]
  · have e1 : c + a + b = a + b + c := by omega
    have d1 : (Nat.ble c 9 && Nat.ble a 9 && Nat.ble b 9 && Nat.ble (c + a + b) 20) =
              (Nat.ble a 9 && Nat.ble b 9 && Nat.ble c 9 && Nat.ble (a + b + c) 20) := by
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    rw [d1, e1, scab]
  · have e1 : c + b + a = a + b + c := by omega
    have d1 : (Nat.ble c 9 && Nat.ble b 9 && Nat.ble a 9 && Nat.ble (c + b + a) 20) =
              (Nat.ble a 9 && Nat.ble b 9 && Nat.ble c 9 && Nat.ble (a + b + c) 20) := by
      apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    rw [d1, e1, s13]

lemma validLine4Clean_holds (s' : Finset (Point 4)) (hs' : IsCap s')
    (γ' : Point 4) (hγ' : γ' ≠ 0) :
    validLine4Clean (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true := by
  unfold validLine4Clean
  have h0 := fiber_upperBound upperBound_3 hs' hγ' 0
  have h1 := fiber_upperBound upperBound_3 hs' hγ' 1
  have h2 := fiber_upperBound upperBound_3 hs' hγ' 2
  have hsum := fiber_card_sum s' γ'
  have hle20 := upperBound_4 s' hs'
  have hb : (Nat.ble (fiber s' γ' 0).card 9 && Nat.ble (fiber s' γ' 1).card 9 &&
      Nat.ble (fiber s' γ' 2).card 9 && Nat.ble ((fiber s' γ' 0).card + (fiber s' γ' 1).card + (fiber s' γ' 2).card) 20) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq]; omega
  rw [hb, Bool.true_and]
  have hn19 : (Nat.beq ((fiber s' γ' 0).card + (fiber s' γ' 1).card + (fiber s' γ' 2).card) 19 &&
      forb4_19 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card) = false := by
    by_cases hc19 : s'.card = 19
    · rw [no_forb4_19 s' hs' hc19 γ' hγ', Bool.and_false]
    · have : Nat.beq ((fiber s' γ' 0).card + (fiber s' γ' 1).card + (fiber s' γ' 2).card) 19 = false :=
        nat_beq_false_of_ne (by omega)
      rw [this, Bool.false_and]
  have hn20 : (Nat.beq ((fiber s' γ' 0).card + (fiber s' γ' 1).card + (fiber s' γ' 2).card) 20 &&
      forb4_20 (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card) = false := by
    by_cases hc20 : s'.card = 20
    · rw [no_forb4_20 s' hs' hc20 γ' hγ', Bool.and_false]
    · have : Nat.beq ((fiber s' γ' 0).card + (fiber s' γ' 1).card + (fiber s' γ' 2).card) 20 = false :=
        nat_beq_false_of_ne (by omega)
      rw [this, Bool.false_and]
  simp [hn19, hn20]

def genSortedPencils (R₁ M : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (M / 3 + 1)).flatMap fun x =>
    let yLo := natMax x (M - R₁ - x)
    let yHi := (M - x) / 2
    (List.range (yHi + 1 - yLo)).map fun d =>
      let y := yLo + d
      (x, y, M - x - y)

lemma mem_genSortedPencils {{R₁ M : ℕ}} (a0 a1 a2 : Fin (R₁ + 1))
    (h01 : a0.val ≤ a1.val) (h12 : a1.val ≤ a2.val) (hsum : a0.val + a1.val + a2.val = M) :
    (a0.val, a1.val, a2.val) ∈ genSortedPencils R₁ M := by
  have ha2 : a2.val ≤ R₁ := Nat.lt_succ_iff.mp a2.isLt
  unfold genSortedPencils
  rw [List.mem_flatMap]
  refine ⟨a0.val, List.mem_range.mpr (by omega), ?_⟩
  dsimp only
  rw [natMax_eq, List.mem_map]
  let yLo := max a0.val (M - R₁ - a0.val)
  refine ⟨a1.val - yLo, List.mem_range.mpr (by dsimp [yLo]; omega), ?_⟩
  have hy : yLo + (a1.val - yLo) = a1.val := by dsimp [yLo]; omega
  have hz : M - a0.val - a1.val = a2.val := by omega
  simp [yLo, hy, hz]

lemma validLine4Clean_sum_le (c0 c1 c2 : Fin 10)
    (h : validLine4Clean c0.val c1.val c2.val = true) : c0.val + c1.val + c2.val ≤ 20 := by
  unfold validLine4Clean at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact h.1.1.2

def memTripleList (x y z : ℕ) (l : List (ℕ × ℕ × ℕ)) : Bool :=
  l.any fun p => Nat.beq p.1 x && Nat.beq p.2.1 y && Nat.beq p.2.2 z

lemma mem_of_memTripleList {{x y z : ℕ}} {{l : List (ℕ × ℕ × ℕ)}}
    (h : memTripleList x y z l = true) : (x, y, z) ∈ l := by
  unfold memTripleList at h
  rw [List.any_eq_true] at h
  rcases h with ⟨⟨a, b, c⟩, hm, heq⟩
  simp only [Bool.and_eq_true, Nat.beq_eq] at heq
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
  exact hm

def checkSortedRowsTable (R₂ : ℕ) (validLine : ℕ → ℕ → ℕ → Bool)
    (sortedRowsBySum : ℕ → List (ℕ × ℕ × ℕ)) : Bool :=
  (List.range (R₂ + 1)).all fun a =>
    (List.range (R₂ + 1 - a)).all fun d1 =>
      let b := a + d1
      (List.range (R₂ + 1 - b)).all fun d2 =>
        let c := b + d2
        if validLine a b c then memTripleList a b c (sortedRowsBySum (a + b + c)) else true

lemma sortedRows_of_check {{R₂ : ℕ}} {{validLine : ℕ → ℕ → ℕ → Bool}}
    {{sortedRowsBySum : ℕ → List (ℕ × ℕ × ℕ)}}
    (hc : checkSortedRowsTable R₂ validLine sortedRowsBySum = true) :
    ∀ c0 c1 c2 : Fin (R₂ + 1),
      c0.val ≤ c1.val → c1.val ≤ c2.val → validLine c0.val c1.val c2.val = true →
      (c0.val, c1.val, c2.val) ∈ sortedRowsBySum (c0.val + c1.val + c2.val) := by
  intro c0 c1 c2 h01 h12 hvl
  have hc2 : c2.val ≤ R₂ := Nat.lt_succ_iff.mp c2.isLt
  unfold checkSortedRowsTable at hc
  rw [List.all_eq_true] at hc
  have s1 := hc c0.val (List.mem_range.mpr (by omega))
  dsimp only at s1; rw [List.all_eq_true] at s1
  have s2 := s1 (c1.val - c0.val) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at s2
  have hb : c0.val + (c1.val - c0.val) = c1.val := by omega
  rw [hb] at s2
  have s3 := s2 (c2.val - c1.val) (List.mem_range.mpr (by omega))
  have hc' : c1.val + (c2.val - c1.val) = c2.val := by omega
  rw [hc', hvl] at s3
  simp only [↓reduceIte] at s3
  exact mem_of_memTripleList s3

def checkAllRowsTable (R₂ : ℕ) (validLine : ℕ → ℕ → ℕ → Bool)
    (rowsBySum : ℕ → List (ℕ × ℕ × ℕ)) : Bool :=
  (List.range (R₂ + 1)).all fun a =>
    (List.range (R₂ + 1)).all fun b =>
      (List.range (R₂ + 1)).all fun c =>
        if validLine a b c then memTripleList a b c (rowsBySum (a + b + c)) else true

lemma allRows_of_check {{R₂ : ℕ}} {{validLine : ℕ → ℕ → ℕ → Bool}}
    {{rowsBySum : ℕ → List (ℕ × ℕ × ℕ)}}
    (hc : checkAllRowsTable R₂ validLine rowsBySum = true) :
    ∀ c0 c1 c2 : Fin (R₂ + 1),
      validLine c0.val c1.val c2.val = true →
      (c0.val, c1.val, c2.val) ∈ rowsBySum (c0.val + c1.val + c2.val) := by
  intro c0 c1 c2 hvl
  unfold checkAllRowsTable at hc
  rw [List.all_eq_true] at hc
  have s1 := hc c0.val (List.mem_range.mpr c0.isLt)
  rw [List.all_eq_true] at s1
  have s2 := s1 c1.val (List.mem_range.mpr c1.isLt)
  rw [List.all_eq_true] at s2
  have s3 := s2 c2.val (List.mem_range.mpr c2.isLt)
  rw [hvl] at s3; simp only [↓reduceIte] at s3
  exact mem_of_memTripleList s3

lemma checkGrids_cons {{R₁ R₂ M : ℕ}} {{validLine : ℕ → ℕ → ℕ → Bool}}
    {{p : ℕ × ℕ × ℕ}} {{ps : List (ℕ × ℕ × ℕ)}}
    {{sortedRowsBySum rowsBySum : ℕ → List (ℕ × ℕ × ℕ)}} {{muZ : ℤ}}
    {{wCnt wPC : ℕ × ℕ × ℕ → ℤ}} {{wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ}}
    (hp : checkGridsSymClamped R₁ R₂ M validLine [p] sortedRowsBySum rowsBySum muZ wCnt wPC wQ wC = true)
    (hps : checkGridsSymClamped R₁ R₂ M validLine ps sortedRowsBySum rowsBySum muZ wCnt wPC wQ wC = true) :
    checkGridsSymClamped R₁ R₂ M validLine (p :: ps) sortedRowsBySum rowsBySum muZ wCnt wPC wQ wC = true := by
  unfold checkGridsSymClamped at hp hps ⊢
  simp only [List.all_cons, List.all_nil, Bool.and_true] at hp
  simp only [List.all_cons, hp, hps, Bool.and_self]

/-! ## Section 6: Symmetric Clamped 1-Step Farkas Verifier & Bounds -/

def check1StepClamped (R M : ℕ) (qWeight cWeight mu : ℤ) : Bool :=
  (List.range (M / 3 + 1)).all fun x =>
    let yLo := natMax x (M - R - x)
    let yHi := (M - x) / 2
    (List.range (yHi + 1 - yLo)).all fun d =>
      let y := yLo + d
      let z := M - x - y
      intBle mu (Int.add (Int.mul qWeight (Int.ofNat (x * x + y * y + z * z)))
                         (Int.mul cWeight (phi3Fast x y z)))

theorem hyperplane_farkas_clamped {{n R M : ℕ}} (hM : 1 ≤ M)
    (hu : UpperBound n R)
    (qWeight cWeight mu : ℤ)
    (hcheck : check1StepClamped R M qWeight cWeight mu = true)
    (hstrict :
      qWeight * ((3 ^ n - 1 : ℤ) * (M : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (M : ℤ)) +
      cWeight * (2 * ((3 ^ (n + 1) : ℤ) * (M : ℤ) - (M : ℤ) ^ 3)) <
      (3 ^ (n + 1) - 1 : ℤ) * mu) :
    UpperBound (n + 1) (M - 1) := by
  refine hyperplane_farkas_upperBound hM hu qWeight cWeight mu (fun a0 a1 a2 hsum => ?_) hstrict
  have ha0 : a0.val ≤ R := Nat.lt_succ_iff.mp a0.isLt
  have ha1 : a1.val ≤ R := Nat.lt_succ_iff.mp a1.isLt
  have ha2 : a2.val ≤ R := Nat.lt_succ_iff.mp a2.isLt
  suffices hsym_ord : ∀ x y z : ℕ, x ≤ y → y ≤ z → z ≤ R → x + y + z = M →
      mu ≤ qWeight * ((x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2) +
           cWeight * phi3 (x : ℤ) (y : ℤ) (z : ℤ) by
    by_cases h01 : a0.val ≤ a1.val
    · by_cases h12 : a1.val ≤ a2.val
      · exact hsym_ord a0.val a1.val a2.val h01 h12 ha2 hsum
      · by_cases h02 : a0.val ≤ a2.val
        · have h := hsym_ord a0.val a2.val a1.val h02 (by omega) ha1 (by omega)
          convert h using 1; unfold phi3; ring
        · have h := hsym_ord a2.val a0.val a1.val (by omega) h01 ha1 (by omega)
          convert h using 1; unfold phi3; ring
    · by_cases h02 : a0.val ≤ a2.val
      · have h := hsym_ord a1.val a0.val a2.val (by omega) h02 ha2 (by omega)
        convert h using 1; unfold phi3; ring
      · by_cases h12 : a1.val ≤ a2.val
        · have h := hsym_ord a1.val a2.val a0.val (by omega) (by omega) ha0 (by omega)
          convert h using 1; unfold phi3; ring
        · have h := hsym_ord a2.val a1.val a0.val (by omega) (by omega) ha0 (by omega)
          convert h using 1; unfold phi3; ring
  intro x y z hxy hyz hzR hxyz
  unfold check1StepClamped at hcheck
  rw [List.all_eq_true] at hcheck
  have hx_mem : x ∈ List.range (M / 3 + 1) := List.mem_range.mpr (by omega)
  have hx_ok := hcheck x hx_mem
  dsimp only at hx_ok
  rw [natMax_eq, List.all_eq_true] at hx_ok
  let yLo := max x (M - R - x)
  have hd_mem : y - yLo ∈ List.range ((M - x) / 2 + 1 - yLo) := List.mem_range.mpr (by dsimp [yLo]; omega)
  have hd_ok := hx_ok (y - yLo) hd_mem
  have hy_eq : yLo + (y - yLo) = y := by dsimp [yLo]; omega
  have hz_eq : M - x - y = z := by omega
  rw [hy_eq, hz_eq, intBle_eq_true_iff, phi3Fast_eq] at hd_ok
  change mu ≤ qWeight * Int.ofNat (x * x + y * y + z * z) + cWeight * phi3 ↑x ↑y ↑z at hd_ok
  rw [Int.ofNat_eq_natCast] at hd_ok
  push_cast at hd_ok
  convert hd_ok using 1
  ring

/-- 1-step cubic Farkas bound `r(5) ≤ 48` (Bruen–Haddad–Wehlau 1998). -/
theorem upperBound_5_1step : UpperBound 5 48 :=
  hyperplane_farkas_clamped (n := 4) (R := 20) (M := 49) (by decide) upperBound_4 100 3 80106 rfl (by decide)

/-- Conditional 1-step cubic Farkas bound `r(6) ≤ 112 ⟹ r(7) ≤ 292` (Elsholtz 2009). -/
theorem upperBound_7_of_upperBound_6 (hu6 : UpperBound 6 112) : UpperBound 7 292 :=
  hyperplane_farkas_clamped (n := 6) (R := 112) (M := 293) (by decide) hu6 10000 76 286169848 rfl (by decide)

/-- Conditional 1-step cubic Farkas bound `r(6) ≤ 112 ⟹ r(8) ≤ 774`. -/
theorem upperBound_8_of_upperBound_6 (hu6 : UpperBound 6 112) : UpperBound 8 774 :=
  hyperplane_farkas_clamped (n := 7) (R := 292) (M := 775) (by decide) (upperBound_7_of_upperBound_6 hu6) 10000 33 2002090066 rfl (by decide)

end CapSetFlag
"""
    (lean_dir / "CapSetFlag" / "ExactSmallCaps.lean").write_text(lean_src, encoding="utf-8")

    dim5_src = f"""module

public import CapSetFlag.ExactSmallCaps

/-!
# Pure-Kernel Proof of `r(5) = 45` and Unconditional 1-Step Bounds for `n = 6, 7, 8`

Auto-generated by `emit_lean_exact_small_caps.py` (zero hand-transcribed constants).
Verifies all 24 pencils (`36,339` normalized `3 × 3` grids) of `M = 46` in the pure `Lean 4`
kernel (`0 sorry`, `0 native_decide`), proving `upperBound_5 : UpperBound 5 45` together with
`upperBound_6_1step`, `upperBound_7_uncond_1step`, and `upperBound_8_uncond_1step`.
-/

@[expose] public section

namespace CapSetFlag

set_option maxHeartbeats 10000000
set_option maxRecDepth 200000

{tbl4_clean}
{c5_code}

{p5_lemmas_str}

private lemma cert5_all_pencils :
    checkGridsSymClamped 20 9 46 validLine4Clean (genSortedPencils 20 46) vl4Clean_sortedRows vl4Clean_rows
      {muZ5} cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC = true := by
  have hp_eq : genSortedPencils 20 46 = {p5_list_lit} := rfl
  rw [hp_eq]
  exact {p5_chain_expr}

/-- **First-Principles Pure-Kernel `Lean 4` Proof of `r(5) ≤ 45`** (Edel–Ferret–Landjev–Storme 2002),
closing the open `Leaps in Bounds` formal verification target `cap-set-5 <= 45`. -/
theorem upperBound_5 : UpperBound 5 45 :=
  codim2_flag_farkas_sym (n := 3) (R₁ := 20) (R₂ := 9) (M := 46) (by decide)
    upperBound_3 upperBound_4 validLine4Clean validLine4Clean_sym validLine4Clean_holds
    validLine4Clean_sum_le (genSortedPencils 20 46) vl4Clean_sortedRows vl4Clean_rows
    mem_genSortedPencils (sortedRows_of_check rfl) (allRows_of_check rfl)
    {yQ5} {yC5} {muX5} {muZ5} cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC
    rfl cert5_all_pencils (by decide)

/-- 1-step cubic Farkas bound `r(6) ≤ 114` (Bierbrauer–Edel 2002), reducing the best `Lean 4`
upper bound in dimension 6 from `486` to `114`. -/
theorem upperBound_6_1step : UpperBound 6 114 :=
  hyperplane_farkas_clamped (n := 5) (R := 45) (M := 115) (by decide) upperBound_5 5000 83 22045166 rfl (by decide)

/-- Unconditional 1-step cubic Farkas bound in dimension 7 directly from `upperBound_6_1step`
(`r(6) ≤ 114 ⟹ r(7) ≤ 296`, reducing `1458` to `296` unconditionally in `Lean 4`). -/
theorem upperBound_7_uncond_1step : UpperBound 7 296 :=
  hyperplane_farkas_clamped (n := 6) (R := 114) (M := 297) (by decide) upperBound_6_1step 10000 74 294030000 rfl (by decide)

/-- Unconditional 1-step cubic Farkas bound in dimension 8 directly from `upperBound_7_uncond_1step`
(`r(7) ≤ 296 ⟹ r(8) ≤ 783`, reducing `4374` to `783` unconditionally in `Lean 4`). -/
theorem upperBound_8_uncond_1step : UpperBound 8 783 :=
  hyperplane_farkas_clamped (n := 7) (R := 296) (M := 784) (by decide) upperBound_7_uncond_1step 10000 32 2048860064 rfl (by decide)

end CapSetFlag
"""
    (lean_dir / "CapSetFlag" / "ExactDim5.lean").write_text(dim5_src, encoding="utf-8")

    root_src = """module

public import CapSetFlag.Basic
public import CapSetFlag.HyperplaneIdentities
public import CapSetFlag.CodimTwoFlag
public import CapSetFlag.GridSymmetry
public import CapSetFlag.ExactSmallCaps
public import CapSetFlag.ExactDim5
public import CapSetFlag.HighDim1Step
"""
    (lean_dir / "CapSetFlag.lean").write_text(root_src, encoding="utf-8")
    print("Wrote CapSetFlag/ExactSmallCaps.lean, CapSetFlag/ExactDim5.lean, and CapSetFlag.lean!")
