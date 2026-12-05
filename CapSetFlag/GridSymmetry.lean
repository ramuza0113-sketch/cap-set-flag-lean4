module

public import CapSetFlag.CodimTwoFlag

/-!
# `S₃ × S₃` Affine Grid Symmetries and O(1)-Clamped Kernel Verification

Under the affine transformations `(i, j) ↦ (1 - i, j)`, `(i, j) ↦ (-i, j)`,
`(i, j) ↦ (i, 1 - j)`, and `(i, j) ↦ (i, -j)` of `𝔽₃²`, any `3 × 3` grid `(c00..c22)`
can be normalized by row permutations and column permutations so that:
1. Row sums are nondecreasing: `a₀ ≤ a₁ ≤ a₂`, and
2. Row 0 entries are nondecreasing: `c00 ≤ c01 ≤ c02`,
while preserving `all12LinesValid validLine`, total sum, and `gridDualVal` identically!
Combined with 3-pencil interval clamping on `(c20, c21)`, this reduces the pure-kernel
`Lean 4` `decide` check for `r(5) ≤ 45` by a factor of `135×` (`~60,000` checks, `< 3s`).
-/

@[expose] public section

namespace CapSetFlag

lemma sort3_comm12 (a b c : ℕ) : sort3 b a c = sort3 a b c := by
  unfold sort3; repeat split_ifs <;> simp_all <;> omega

lemma sort3_comm23 (a b c : ℕ) : sort3 a c b = sort3 a b c := by
  unfold sort3; repeat split_ifs <;> simp_all <;> omega

lemma sort3_comm13 (a b c : ℕ) : sort3 c b a = sort3 a b c := by
  rw [sort3_comm12, sort3_comm23, sort3_comm12]

lemma phi3_comm12 (a b c : ℤ) : phi3 b a c = phi3 a b c := by
  unfold phi3; ring

lemma phi3_comm23 (a b c : ℤ) : phi3 a c b = phi3 a b c := by
  unfold phi3; ring

lemma gridDualVal_swapR01 (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) :
    gridDualVal wCnt wPC wQ wC c10 c11 c12 c00 c01 c02 c20 c21 c22 =
    gridDualVal wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22 := by
  unfold gridDualVal pencilDualVal
  dsimp only
  rw [sort3_comm12 (c00 + c01 + c02) (c10 + c11 + c12) (c20 + c21 + c22)]
  have h10 : c10 + c00 + c20 = c00 + c10 + c20 := by omega
  have h11 : c11 + c01 + c21 = c01 + c11 + c21 := by omega
  have h12 : c12 + c02 + c22 = c02 + c12 + c22 := by omega
  have h20 : c10 + c21 + c02 = c10 + c21 + c02 := rfl
  have h21 : c00 + c11 + c22 = c00 + c11 + c22 := rfl
  have h22 : c20 + c01 + c12 = c20 + c01 + c12 := rfl
  rw [h10, h11, h12,
    sort3_comm12 (c00 + c11 + c22) (c10 + c21 + c02) (c20 + c01 + c12),
    sort3_comm12 (c00 + c21 + c12) (c10 + c01 + c22) (c20 + c11 + c02)]
  unfold crossCubic3x3 phi3
  ring

lemma gridDualVal_swapR12 (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) :
    gridDualVal wCnt wPC wQ wC c00 c01 c02 c20 c21 c22 c10 c11 c12 =
    gridDualVal wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22 := by
  unfold gridDualVal pencilDualVal
  dsimp only
  rw [sort3_comm23 (c00 + c01 + c02) (c10 + c11 + c12) (c20 + c21 + c22)]
  have h10 : c00 + c20 + c10 = c00 + c10 + c20 := by omega
  have h11 : c01 + c21 + c11 = c01 + c11 + c21 := by omega
  have h12 : c02 + c22 + c12 = c02 + c12 + c22 := by omega
  have hd0 : c00 + c11 + c22 = c00 + c11 + c22 := rfl
  have hd1 : c20 + c01 + c12 = c20 + c01 + c12 := rfl
  have hd2 : c10 + c21 + c02 = c10 + c21 + c02 := rfl
  rw [h10, h11, h12,
    sort3_comm23 (c00 + c11 + c22) (c10 + c21 + c02) (c20 + c01 + c12),
    sort3_comm23 (c00 + c21 + c12) (c10 + c01 + c22) (c20 + c11 + c02)]
  unfold crossCubic3x3 phi3
  ring

lemma gridDualVal_swapC01 (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) :
    gridDualVal wCnt wPC wQ wC c01 c00 c02 c11 c10 c12 c21 c20 c22 =
    gridDualVal wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22 := by
  unfold gridDualVal pencilDualVal
  dsimp only
  have hr0 : c01 + c00 + c02 = c00 + c01 + c02 := by omega
  have hr1 : c11 + c10 + c12 = c10 + c11 + c12 := by omega
  have hr2 : c21 + c20 + c22 = c20 + c21 + c22 := by omega
  have hp20 : c01 + c20 + c12 = c20 + c01 + c12 := by omega
  have hp21 : c11 + c00 + c22 = c00 + c11 + c22 := by omega
  have hp22 : c21 + c10 + c02 = c10 + c21 + c02 := by omega
  have hp30 : c01 + c10 + c22 = c10 + c01 + c22 := by omega
  have hp31 : c11 + c20 + c02 = c20 + c11 + c02 := by omega
  have hp32 : c21 + c00 + c12 = c00 + c21 + c12 := by omega
  rw [hr0, hr1, hr2, hp20, hp21, hp22, hp30, hp31, hp32,
    sort3_comm12 (c00 + c10 + c20) (c01 + c11 + c21) (c02 + c12 + c22),
    sort3_comm12 (c00 + c11 + c22) (c20 + c01 + c12) (c10 + c21 + c02),
    sort3_comm23 (c00 + c11 + c22) (c10 + c21 + c02) (c20 + c01 + c12),
    sort3_comm23 (c10 + c01 + c22) (c00 + c21 + c12) (c20 + c11 + c02),
    sort3_comm12 (c00 + c21 + c12) (c10 + c01 + c22) (c20 + c11 + c02)]
  unfold crossCubic3x3 phi3
  ring

lemma gridDualVal_swapC12 (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) :
    gridDualVal wCnt wPC wQ wC c00 c02 c01 c10 c12 c11 c20 c22 c21 =
    gridDualVal wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22 := by
  unfold gridDualVal pencilDualVal
  dsimp only
  have hr0 : c00 + c02 + c01 = c00 + c01 + c02 := by omega
  have hr1 : c10 + c12 + c11 = c10 + c11 + c12 := by omega
  have hr2 : c20 + c22 + c21 = c20 + c21 + c22 := by omega
  have hp20 : c00 + c22 + c11 = c00 + c11 + c22 := by omega
  have hp21 : c10 + c02 + c21 = c10 + c21 + c02 := by omega
  have hp22 : c20 + c12 + c01 = c20 + c01 + c12 := by omega
  have hp30 : c00 + c12 + c21 = c00 + c21 + c12 := by omega
  have hp31 : c10 + c22 + c01 = c10 + c01 + c22 := by omega
  have hp32 : c20 + c02 + c11 = c20 + c11 + c02 := by omega
  rw [hr0, hr1, hr2, hp20, hp21, hp22, hp30, hp31, hp32,
    sort3_comm23 (c00 + c10 + c20) (c01 + c11 + c21) (c02 + c12 + c22)]
  unfold crossCubic3x3 phi3
  ring

lemma all12_swapR01 (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧ validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧ validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ)
    (h : all12LinesValid validLine c00 c01 c02 c10 c11 c12 c20 c21 c22 = true) :
    all12LinesValid validLine c10 c11 c12 c00 c01 c02 c20 c21 c22 = true := by
  unfold all12LinesValid at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  rw [← (hsym c00 c10 c20).2.1, ← (hsym c01 c11 c21).2.1, ← (hsym c02 c12 c22).2.1]
  tauto

lemma all12_swapR12 (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧ validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧ validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ)
    (h : all12LinesValid validLine c00 c01 c02 c10 c11 c12 c20 c21 c22 = true) :
    all12LinesValid validLine c00 c01 c02 c20 c21 c22 c10 c11 c12 = true := by
  unfold all12LinesValid at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  rw [← (hsym c00 c10 c20).1, ← (hsym c01 c11 c21).1, ← (hsym c02 c12 c22).1]
  tauto

lemma all12_swapC01 (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧ validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧ validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ)
    (h : all12LinesValid validLine c00 c01 c02 c10 c11 c12 c20 c21 c22 = true) :
    all12LinesValid validLine c01 c00 c02 c11 c10 c12 c21 c20 c22 = true := by
  unfold all12LinesValid at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  rw [← (hsym c00 c01 c02).2.1, ← (hsym c10 c11 c12).2.1, ← (hsym c20 c21 c22).2.1,
      ← (hsym c20 c01 c12).2.1, ← (hsym c00 c11 c22).2.1, ← (hsym c10 c21 c02).2.1,
      ← (hsym c10 c01 c22).2.1, ← (hsym c20 c11 c02).2.1, ← (hsym c00 c21 c12).2.1]
  tauto

lemma all12_swapC12 (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧ validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧ validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ)
    (h : all12LinesValid validLine c00 c01 c02 c10 c11 c12 c20 c21 c22 = true) :
    all12LinesValid validLine c00 c02 c01 c10 c12 c11 c20 c22 c21 = true := by
  unfold all12LinesValid at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  rw [← (hsym c00 c01 c02).1, ← (hsym c10 c11 c12).1, ← (hsym c20 c21 c22).1,
      ← (hsym c00 c11 c22).1, ← (hsym c10 c21 c02).1, ← (hsym c20 c01 c12).1,
      ← (hsym c00 c21 c12).1, ← (hsym c10 c01 c22).1, ← (hsym c20 c11 c02).1]
  tauto

/-- Kernel-primitive integer `≤` (`Bool`, zero `Decidable` proof terms or Mathlib typeclasses). -/
def intBle : ℤ → ℤ → Bool
  | Int.ofNat a, Int.ofNat b => Nat.ble a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc a, Int.negSucc b => Nat.ble b a

lemma intBle_eq_true_iff (x y : ℤ) : intBle x y = true ↔ x ≤ y := by
  cases x <;> cases y <;> simp [intBle, Nat.ble_eq] <;> omega

/-- Kernel-primitive `sort3` using `Nat.ble` (zero `Decidable` proof terms). -/
def sort3Fast (a b c : ℕ) : ℕ × ℕ × ℕ :=
  if Nat.ble a b then
    if Nat.ble b c then (a, b, c)
    else if Nat.ble a c then (a, c, b) else (c, a, b)
  else
    if Nat.ble a c then (b, a, c)
    else if Nat.ble b c then (b, c, a) else (c, b, a)

lemma sort3Fast_eq (a b c : ℕ) : sort3Fast a b c = sort3 a b c := by
  unfold sort3Fast sort3
  by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c <;> by_cases hac : a ≤ c <;>
    simp [hab, hbc, hac, Nat.ble_eq]

/-- Kernel-primitive `phi3` on `ℕ` inputs using direct `Int` core operations (zero `CommRing` / `HPow` dictionaries). -/
def phi3Fast (a0 a1 a2 : ℕ) : ℤ :=
  let x0 := Int.ofNat a0
  let x1 := Int.ofNat a1
  let x2 := Int.ofNat a2
  let t0 := Int.sub (Int.sub (Int.mul 2 x0) x1) x2
  let t1 := Int.sub (Int.sub (Int.mul 2 x1) x0) x2
  let t2 := Int.sub (Int.sub (Int.mul 2 x2) x0) x1
  Int.mul (Int.mul t0 t1) t2

lemma phi3Fast_eq (a0 a1 a2 : ℕ) : phi3Fast a0 a1 a2 = phi3 (a0 : ℤ) (a1 : ℤ) (a2 : ℤ) := by
  unfold phi3Fast phi3
  rfl

/-- Kernel-primitive `crossCubic3x3` on `ℕ` inputs (`Nat` arithmetic + single `Int.ofNat`). -/
def crossCubic3x3Fast (r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℕ) : ℤ :=
  Int.ofNat (
    r00 * (r10 * r20 + r11 * r22 + r12 * r21) +
    r01 * (r10 * r22 + r11 * r21 + r12 * r20) +
    r02 * (r10 * r21 + r11 * r20 + r12 * r22)
  )

lemma crossCubic3x3Fast_eq (r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℕ) :
    crossCubic3x3Fast r00 r01 r02 r10 r11 r12 r20 r21 r22 =
    crossCubic3x3 (r00 : ℤ) (r01 : ℤ) (r02 : ℤ) (r10 : ℤ) (r11 : ℤ) (r12 : ℤ) (r20 : ℤ) (r21 : ℤ) (r22 : ℤ) := by
  unfold crossCubic3x3Fast crossCubic3x3
  rw [Int.ofNat_eq_natCast]
  push_cast
  ring

/-- Kernel-primitive `pencilDualVal` free of Mathlib `CommRing` / `HPow` dictionaries. -/
def pencilDualValFast (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℕ) : ℤ :=
  let a0 := r00 + r01 + r02
  let a1 := r10 + r11 + r12
  let a2 := r20 + r21 + r22
  let T := sort3Fast a0 a1 a2
  let q0 := Int.ofNat (r00 * r00 + r01 * r01 + r02 * r02)
  let q1 := Int.ofNat (r10 * r10 + r11 * r11 + r12 * r12)
  let q2 := Int.ofNat (r20 * r20 + r21 * r21 + r22 * r22)
  Int.add
    (Int.add
      (Int.add (wCnt T) (Int.mul (wPC T) (crossCubic3x3Fast r00 r01 r02 r10 r11 r12 r20 r21 r22)))
      (Int.add (Int.mul (wQ T a0) q0) (Int.mul (wC T a0) (phi3Fast r00 r01 r02))))
    (Int.add
      (Int.add (Int.mul (wQ T a1) q1) (Int.mul (wC T a1) (phi3Fast r10 r11 r12)))
      (Int.add (Int.mul (wQ T a2) q2) (Int.mul (wC T a2) (phi3Fast r20 r21 r22))))

lemma pencilDualValFast_eq (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℕ) :
    pencilDualValFast wCnt wPC wQ wC r00 r01 r02 r10 r11 r12 r20 r21 r22 =
    pencilDualVal wCnt wPC wQ wC r00 r01 r02 r10 r11 r12 r20 r21 r22 := by
  unfold pencilDualValFast pencilDualVal
  dsimp only
  rw [sort3Fast_eq, crossCubic3x3Fast_eq, phi3Fast_eq, phi3Fast_eq, phi3Fast_eq]
  change (wCnt (sort3 (r00 + r01 + r02) (r10 + r11 + r12) (r20 + r21 + r22)) +
      wPC (sort3 (r00 + r01 + r02) (r10 + r11 + r12) (r20 + r21 + r22)) *
        crossCubic3x3 ↑r00 ↑r01 ↑r02 ↑r10 ↑r11 ↑r12 ↑r20 ↑r21 ↑r22 +
      (wQ (sort3 (r00 + r01 + r02) (r10 + r11 + r12) (r20 + r21 + r22)) (r00 + r01 + r02) *
          ↑(r00 * r00 + r01 * r01 + r02 * r02) +
        wC (sort3 (r00 + r01 + r02) (r10 + r11 + r12) (r20 + r21 + r22)) (r00 + r01 + r02) *
          phi3 ↑r00 ↑r01 ↑r02)) +
      (wQ (sort3 (r00 + r01 + r02) (r10 + r11 + r12) (r20 + r21 + r22)) (r10 + r11 + r12) *
          ↑(r10 * r10 + r11 * r11 + r12 * r12) +
        wC (sort3 (r00 + r01 + r02) (r10 + r11 + r12) (r20 + r21 + r22)) (r10 + r11 + r12) *
          phi3 ↑r10 ↑r11 ↑r12 +
      (wQ (sort3 (r00 + r01 + r02) (r10 + r11 + r12) (r20 + r21 + r22)) (r20 + r21 + r22) *
          ↑(r20 * r20 + r21 * r21 + r22 * r22) +
        wC (sort3 (r00 + r01 + r02) (r10 + r11 + r12) (r20 + r21 + r22)) (r20 + r21 + r22) *
          phi3 ↑r20 ↑r21 ↑r22)) = _
  push_cast
  ring

def gridDualValFast (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) : ℤ :=
  Int.add
    (Int.add
      (pencilDualValFast wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22)
      (pencilDualValFast wCnt wPC wQ wC c00 c10 c20 c01 c11 c21 c02 c12 c22))
    (Int.add
      (pencilDualValFast wCnt wPC wQ wC c00 c21 c12 c10 c01 c22 c20 c11 c02)
      (pencilDualValFast wCnt wPC wQ wC c00 c11 c22 c10 c21 c02 c20 c01 c12))

lemma gridDualValFast_eq (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) :
    gridDualValFast wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22 =
    gridDualVal wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22 := by
  unfold gridDualValFast gridDualVal
  change (pencilDualValFast wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22 +
      pencilDualValFast wCnt wPC wQ wC c00 c10 c20 c01 c11 c21 c02 c12 c22) +
    (pencilDualValFast wCnt wPC wQ wC c00 c21 c12 c10 c01 c22 c20 c11 c02 +
      pencilDualValFast wCnt wPC wQ wC c00 c11 c22 c10 c21 c02 c20 c01 c12) = _
  rw [pencilDualValFast_eq, pencilDualValFast_eq, pencilDualValFast_eq, pencilDualValFast_eq]
  ring

def natMax (a b : ℕ) : ℕ := if Nat.ble a b then b else a
def natMin (a b : ℕ) : ℕ := if Nat.ble a b then a else b

lemma natMax_eq (a b : ℕ) : natMax a b = max a b := by
  unfold natMax; by_cases h : a ≤ b <;> simp [h, Nat.ble_eq, max_def]

lemma natMin_eq (a b : ℕ) : natMin a b = min a b := by
  unfold natMin; by_cases h : a ≤ b <;> simp [h, Nat.ble_eq, min_def]

/-- Executable symmetric O(1)-clamped grid verifier using ONLY GMP kernel primitives (`Nat.ble`, `intBle`). -/
def checkGridsSymClamped (R₁ R₂ M : ℕ)
    (validLine : ℕ → ℕ → ℕ → Bool)
    (sortedPencils : List (ℕ × ℕ × ℕ))
    (sortedRowsBySum rowsBySum : ℕ → List (ℕ × ℕ × ℕ))
    (muZ : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ)
    (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ) : Bool :=
  let minL := M - 2 * R₁
  sortedPencils.all fun (a0, a1, a2) =>
    (sortedRowsBySum a0).all fun (c00, c01, c02) =>
      (rowsBySum a1).all fun (c10, c11, c12) =>
        let s20a := c00 + c10; let s20b := c02 + c11; let s20c := c01 + c12
        let s21a := c01 + c11; let s21b := c00 + c12; let s21c := c02 + c10
        let s22a := c02 + c12; let s22b := c01 + c10; let s22c := c00 + c11
        if Nat.ble s20a R₁ && Nat.ble s20b R₁ && Nat.ble s20c R₁ &&
           Nat.ble s21a R₁ && Nat.ble s21b R₁ && Nat.ble s21c R₁ &&
           Nat.ble s22a R₁ && Nat.ble s22b R₁ && Nat.ble s22c R₁ then
          let lo0 := natMax (minL - s20a) (natMax (minL - s20b) (minL - s20c))
          let hi0 := natMin R₂ (natMin (R₁ - s20a) (natMin (R₁ - s20b) (R₁ - s20c)))
          let lo1 := natMax (minL - s21a) (natMax (minL - s21b) (minL - s21c))
          let hi1 := natMin R₂ (natMin (R₁ - s21a) (natMin (R₁ - s21b) (R₁ - s21c)))
          let lo2 := natMax (minL - s22a) (natMax (minL - s22b) (minL - s22c))
          let hi2 := natMin R₂ (natMin (R₁ - s22a) (natMin (R₁ - s22b) (R₁ - s22c)))
          if Nat.ble lo0 hi0 && Nat.ble lo1 hi1 && Nat.ble lo2 hi2 &&
             Nat.ble (lo0 + lo1 + lo2) a2 && Nat.ble a2 (hi0 + hi1 + hi2) then
            let c20Lo := natMax lo0 (a2 - hi1 - hi2)
            let c20Hi := natMin hi0 (a2 - lo1 - lo2)
            (List.range' c20Lo (c20Hi + 1 - c20Lo)).all fun c20 =>
              if validLine c00 c10 c20 && validLine c02 c11 c20 && validLine c01 c12 c20 then
                let rem := a2 - c20
                let c21Lo := natMax lo1 (rem - hi2)
                let c21Hi := natMin hi1 (rem - lo2)
                (List.range' c21Lo (c21Hi + 1 - c21Lo)).all fun c21 =>
                  let c22 := rem - c21
                  if validLine c20 c21 c22 &&
                     validLine c01 c11 c21 && validLine c02 c12 c22 &&
                     validLine c00 c12 c21 && validLine c01 c10 c22 &&
                     validLine c00 c11 c22 && validLine c02 c10 c21 then
                    intBle muZ (gridDualValFast wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22)
                  else true
              else true
          else true
        else true

/-- Soundness of `checkGridsSymClamped` for ANY `3 × 3` grid in `Fin (R₂ + 1)^9`! -/
theorem gridDualVal_ge_of_checkGridsSymClamped {R₁ R₂ M : ℕ}
    (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧ validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧ validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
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
    (muZ : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ)
    (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (hcheck : checkGridsSymClamped R₁ R₂ M validLine sortedPencils sortedRowsBySum rowsBySum muZ wCnt wPC wQ wC = true)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : Fin (R₂ + 1))
    (hsum : (c00.val + c01.val + c02.val) + (c10.val + c11.val + c12.val) + (c20.val + c21.val + c22.val) = M)
    (h12 : all12LinesValid validLine c00.val c01.val c02.val c10.val c11.val c12.val c20.val c21.val c22.val = true) :
    muZ ≤ gridDualVal wCnt wPC wQ wC c00.val c01.val c02.val c10.val c11.val c12.val c20.val c21.val c22.val := by
  -- Step A: Suffices to prove for grids that ALREADY satisfy `r0_sum ≤ r1_sum ≤ r2_sum` AND `c00 ≤ c01 ≤ c02`!
  have hnorm : ∀ (x00 x01 x02 x10 x11 x12 x20 x21 x22 : Fin (R₂ + 1)),
      (x00.val + x01.val + x02.val) ≤ (x10.val + x11.val + x12.val) →
      (x10.val + x11.val + x12.val) ≤ (x20.val + x21.val + x22.val) →
      x00.val ≤ x01.val → x01.val ≤ x02.val →
      (x00.val + x01.val + x02.val) + (x10.val + x11.val + x12.val) + (x20.val + x21.val + x22.val) = M →
      all12LinesValid validLine x00.val x01.val x02.val x10.val x11.val x12.val x20.val x21.val x22.val = true →
      muZ ≤ gridDualVal wCnt wPC wQ wC x00.val x01.val x02.val x10.val x11.val x12.val x20.val x21.val x22.val := by
    intro x00 x01 x02 x10 x11 x12 x20 x21 x22 hr01 hr12 hc01 hc12 hxsum hx12
    have hx12' := hx12; unfold all12LinesValid at hx12'; simp only [Bool.and_eq_true] at hx12'
    rcases hx12' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨vl_r0, vl_r1⟩, vl_r2⟩, vl_c0⟩, vl_c1⟩, vl_c2⟩, vl_d0⟩, vl_d1⟩, vl_d2⟩, vl_g0⟩, vl_g1⟩, vl_g2⟩
    have ha0_le := hLineSum x00 x01 x02 vl_r0
    have ha1_le := hLineSum x10 x11 x12 vl_r1
    have ha2_le := hLineSum x20 x21 x22 vl_r2
    have hc0_le := hLineSum x00 x10 x20 vl_c0
    have hc1_le := hLineSum x01 x11 x21 vl_c1
    have hc2_le := hLineSum x02 x12 x22 vl_c2
    have hd0_le := hLineSum x00 x21 x12 vl_d0
    have hd1_le := hLineSum x10 x01 x22 vl_d1
    have hd2_le := hLineSum x20 x11 x02 vl_d2
    have hg0_le := hLineSum x00 x11 x22 vl_g0
    have hg1_le := hLineSum x10 x21 x02 vl_g1
    have hg2_le := hLineSum x20 x01 x12 vl_g2
    let f0 : Fin (R₁ + 1) := ⟨x00.val + x01.val + x02.val, Nat.lt_succ_of_le ha0_le⟩
    let f1 : Fin (R₁ + 1) := ⟨x10.val + x11.val + x12.val, Nat.lt_succ_of_le ha1_le⟩
    let f2 : Fin (R₁ + 1) := ⟨x20.val + x21.val + x22.val, Nat.lt_succ_of_le ha2_le⟩
    have hmp := hSortedPencils f0 f1 f2 hr01 hr12 hxsum
    have hmr0 := hSortedRows x00 x01 x02 hc01 hc12 vl_r0
    have hmr1 := hRows x10 x11 x12 vl_r1
    unfold checkGridsSymClamped at hcheck
    have s1 := (List.all_eq_true.mp hcheck) (f0.val, f1.val, f2.val) hmp
    have s2 := (List.all_eq_true.mp s1) (x00.val, x01.val, x02.val) hmr0
    have s3 := (List.all_eq_true.mp s2) (x10.val, x11.val, x12.val) hmr1
    dsimp only [f0, f1, f2] at s3
    simp only [natMax_eq, natMin_eq] at s3
    have hcond1 : (Nat.ble (x00.val + x10.val) R₁ && Nat.ble (x02.val + x11.val) R₁ && Nat.ble (x01.val + x12.val) R₁ &&
        Nat.ble (x01.val + x11.val) R₁ && Nat.ble (x00.val + x12.val) R₁ && Nat.ble (x02.val + x10.val) R₁ &&
        Nat.ble (x02.val + x12.val) R₁ && Nat.ble (x01.val + x10.val) R₁ && Nat.ble (x00.val + x11.val) R₁) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq]; omega
    simp only [hcond1, ↓reduceIte] at s3
    let minL := M - 2 * R₁
    let lo0 := max (minL - (x00.val + x10.val)) (max (minL - (x02.val + x11.val)) (minL - (x01.val + x12.val)))
    let hi0 := min R₂ (min (R₁ - (x00.val + x10.val)) (min (R₁ - (x02.val + x11.val)) (R₁ - (x01.val + x12.val))))
    let lo1 := max (minL - (x01.val + x11.val)) (max (minL - (x00.val + x12.val)) (minL - (x02.val + x10.val)))
    let hi1 := min R₂ (min (R₁ - (x01.val + x11.val)) (min (R₁ - (x00.val + x12.val)) (R₁ - (x02.val + x10.val))))
    let lo2 := max (minL - (x02.val + x12.val)) (max (minL - (x01.val + x10.val)) (minL - (x00.val + x11.val)))
    let hi2 := min R₂ (min (R₁ - (x02.val + x12.val)) (min (R₁ - (x01.val + x10.val)) (R₁ - (x00.val + x11.val))))
    have hx20_lo : lo0 ≤ x20.val := by
      dsimp [lo0, minL]; simp only [Nat.max_le]; omega
    have hx20_hi : x20.val ≤ hi0 := by
      have := x20.isLt; dsimp [hi0]; simp only [Nat.le_min]; omega
    have hx21_lo : lo1 ≤ x21.val := by
      dsimp [lo1, minL]; simp only [Nat.max_le]; omega
    have hx21_hi : x21.val ≤ hi1 := by
      have := x21.isLt; dsimp [hi1]; simp only [Nat.le_min]; omega
    have hx22_lo : lo2 ≤ x22.val := by
      dsimp [lo2, minL]; simp only [Nat.max_le]; omega
    have hx22_hi : x22.val ≤ hi2 := by
      have := x22.isLt; dsimp [hi2]; simp only [Nat.le_min]; omega
    have hcond2 : (Nat.ble lo0 hi0 && Nat.ble lo1 hi1 && Nat.ble lo2 hi2 &&
        Nat.ble (lo0 + lo1 + lo2) (x20.val + x21.val + x22.val) &&
        Nat.ble (x20.val + x21.val + x22.val) (hi0 + hi1 + hi2)) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq]; clear_value lo0 hi0 lo1 hi1 lo2 hi2; omega
    change (if (Nat.ble lo0 hi0 && Nat.ble lo1 hi1 && Nat.ble lo2 hi2 &&
        Nat.ble (lo0 + lo1 + lo2) (x20.val + x21.val + x22.val) &&
        Nat.ble (x20.val + x21.val + x22.val) (hi0 + hi1 + hi2)) = true then _ else true) = true at s3
    simp only [hcond2, ↓reduceIte] at s3
    let c20Lo := max lo0 (x20.val + x21.val + x22.val - hi1 - hi2)
    let c20Hi := min hi0 (x20.val + x21.val + x22.val - lo1 - lo2)
    have hc20_lo : c20Lo ≤ x20.val := by
      dsimp [c20Lo]; rw [Nat.max_le]; clear_value lo0 hi0 lo1 hi1 lo2 hi2; omega
    have hc20_hi : x20.val ≤ c20Hi := by
      dsimp [c20Hi]; rw [Nat.le_min]; clear_value lo0 hi0 lo1 hi1 lo2 hi2; omega
    have hmem20 : x20.val ∈ List.range' c20Lo (c20Hi + 1 - c20Lo) := by
      rw [List.mem_range']
      refine ⟨x20.val - c20Lo, ?_, ?_⟩ <;> (clear_value c20Lo c20Hi lo0 hi0 lo1 hi1 lo2 hi2; omega)
    have s4 := (List.all_eq_true.mp s3) x20.val hmem20
    have hv_d2 : validLine x02.val x11.val x20.val = true := by
      rw [← (hsym x20.val x11.val x02.val).2.2.2.2]; exact vl_d2
    have hv_g2 : validLine x01.val x12.val x20.val = true := by
      rw [← (hsym x20.val x01.val x12.val).2.2.1]; exact vl_g2
    have hv3 : (validLine x00.val x10.val x20.val && validLine x02.val x11.val x20.val && validLine x01.val x12.val x20.val) = true := by
      simp [vl_c0, hv_d2, hv_g2]
    simp only [hv3, ↓reduceIte] at s4
    let rem := x20.val + x21.val + x22.val - x20.val
    let c21Lo := max lo1 (rem - hi2)
    let c21Hi := min hi1 (rem - lo2)
    have hc21_lo : c21Lo ≤ x21.val := by
      dsimp [c21Lo, rem]; rw [Nat.max_le]; clear_value lo0 hi0 lo1 hi1 lo2 hi2; omega
    have hc21_hi : x21.val ≤ c21Hi := by
      dsimp [c21Hi, rem]; rw [Nat.le_min]; clear_value lo0 hi0 lo1 hi1 lo2 hi2; omega
    have hmem21 : x21.val ∈ List.range' c21Lo (c21Hi + 1 - c21Lo) := by
      rw [List.mem_range']
      refine ⟨x21.val - c21Lo, ?_, ?_⟩ <;> (clear_value c21Lo c21Hi rem lo0 hi0 lo1 hi1 lo2 hi2; omega)
    have s5 := (List.all_eq_true.mp s4) x21.val hmem21
    rw [show x20.val + x21.val + x22.val - x20.val - x21.val = x22.val by omega] at s5
    have hv_d0 : validLine x00.val x12.val x21.val = true := by
      rw [← (hsym x00.val x21.val x12.val).1]; exact vl_d0
    have hv_d1 : validLine x01.val x10.val x22.val = true := by
      rw [← (hsym x10.val x01.val x22.val).2.1]; exact vl_d1
    have hv_g1 : validLine x02.val x10.val x21.val = true := by
      rw [← (hsym x10.val x21.val x02.val).2.2.2.1]; exact vl_g1
    have hv7 : (validLine x20.val x21.val x22.val &&
        validLine x01.val x11.val x21.val && validLine x02.val x12.val x22.val &&
        validLine x00.val x12.val x21.val && validLine x01.val x10.val x22.val &&
        validLine x00.val x11.val x22.val && validLine x02.val x10.val x21.val) = true := by
      simp [vl_r2, vl_c1, vl_c2, hv_d0, hv_d1, vl_g0, hv_g1]
    simp only [hv7, ↓reduceIte] at s5
    rw [← gridDualValFast_eq]
    exact (intBle_eq_true_iff _ _).mp s5

  -- Step B: Reduce column-sorting for a row-sorted grid (`r0 ≤ r1 ≤ r2`) via 6 cases of `(y00, y01, y02)`:
  have hrow_sorted : ∀ (y00 y01 y02 y10 y11 y12 y20 y21 y22 : Fin (R₂ + 1)),
      (y00.val + y01.val + y02.val) ≤ (y10.val + y11.val + y12.val) →
      (y10.val + y11.val + y12.val) ≤ (y20.val + y21.val + y22.val) →
      (y00.val + y01.val + y02.val) + (y10.val + y11.val + y12.val) + (y20.val + y21.val + y22.val) = M →
      all12LinesValid validLine y00.val y01.val y02.val y10.val y11.val y12.val y20.val y21.val y22.val = true →
      muZ ≤ gridDualVal wCnt wPC wQ wC y00.val y01.val y02.val y10.val y11.val y12.val y20.val y21.val y22.val := by
    intro y00 y01 y02 y10 y11 y12 y20 y21 y22 hr01 hr12 hysum hy12
    by_cases h01 : y00.val ≤ y01.val
    · by_cases h12' : y01.val ≤ y02.val
      · exact hnorm y00 y01 y02 y10 y11 y12 y20 y21 y22 hr01 hr12 h01 h12' hysum hy12
      · by_cases h02 : y00.val ≤ y02.val
        · -- `y00 ≤ y02 < y01`: swap C12!
          rw [← gridDualVal_swapC12]
          exact hnorm y00 y02 y01 y10 y12 y11 y20 y22 y21 (by omega) (by omega) h02 (by omega) (by omega)
            (all12_swapC12 validLine hsym _ _ _ _ _ _ _ _ _ hy12)
        · -- `y02 < y00 ≤ y01`: swap C12 then swap C01 (`(y02, y00, y01)`)!
          rw [← gridDualVal_swapC12, ← gridDualVal_swapC01]
          exact hnorm y02 y00 y01 y12 y10 y11 y22 y20 y21 (by omega) (by omega) (by omega) h01 (by omega)
            (all12_swapC01 validLine hsym _ _ _ _ _ _ _ _ _ (all12_swapC12 validLine hsym _ _ _ _ _ _ _ _ _ hy12))
    · by_cases h02 : y00.val ≤ y02.val
      · -- `y01 < y00 ≤ y02`: swap C01!
        rw [← gridDualVal_swapC01]
        exact hnorm y01 y00 y02 y11 y10 y12 y21 y20 y22 (by omega) (by omega) (by omega) h02 (by omega)
          (all12_swapC01 validLine hsym _ _ _ _ _ _ _ _ _ hy12)
      · by_cases h12' : y01.val ≤ y02.val
        · -- `y01 ≤ y02 < y00`: swap C01 then swap C12 (`(y01, y02, y00)`)!
          rw [← gridDualVal_swapC01, ← gridDualVal_swapC12]
          exact hnorm y01 y02 y00 y11 y12 y10 y21 y22 y20 (by omega) (by omega) h12' (by omega) (by omega)
            (all12_swapC12 validLine hsym _ _ _ _ _ _ _ _ _ (all12_swapC01 validLine hsym _ _ _ _ _ _ _ _ _ hy12))
        · -- `y02 < y01 < y00`: swap C01, swap C12, swap C01 (`(y02, y01, y00)`)!
          rw [← gridDualVal_swapC01, ← gridDualVal_swapC12, ← gridDualVal_swapC01]
          exact hnorm y02 y01 y00 y12 y11 y10 y22 y21 y20 (by omega) (by omega) (by omega) (by omega) (by omega)
            (all12_swapC01 validLine hsym _ _ _ _ _ _ _ _ _
              (all12_swapC12 validLine hsym _ _ _ _ _ _ _ _ _
                (all12_swapC01 validLine hsym _ _ _ _ _ _ _ _ _ hy12)))

  -- Step C: Reduce arbitrary row sums `(s0, s1, s2)` via 6 cases of row permutations!
  let s0 := c00.val + c01.val + c02.val
  let s1 := c10.val + c11.val + c12.val
  let s2 := c20.val + c21.val + c22.val
  by_cases hr01 : s0 ≤ s1
  · by_cases hr12 : s1 ≤ s2
    · exact hrow_sorted c00 c01 c02 c10 c11 c12 c20 c21 c22 hr01 hr12 hsum h12
    · by_cases hr02 : s0 ≤ s2
      · rw [← gridDualVal_swapR12]
        exact hrow_sorted c00 c01 c02 c20 c21 c22 c10 c11 c12 hr02 (by omega) (by omega)
          (all12_swapR12 validLine hsym _ _ _ _ _ _ _ _ _ h12)
      · rw [← gridDualVal_swapR12, ← gridDualVal_swapR01]
        exact hrow_sorted c20 c21 c22 c00 c01 c02 c10 c11 c12 (by omega) hr01 (by omega)
          (all12_swapR01 validLine hsym _ _ _ _ _ _ _ _ _ (all12_swapR12 validLine hsym _ _ _ _ _ _ _ _ _ h12))
  · by_cases hr02 : s0 ≤ s2
    · rw [← gridDualVal_swapR01]
      exact hrow_sorted c10 c11 c12 c00 c01 c02 c20 c21 c22 (by omega) hr02 (by omega)
        (all12_swapR01 validLine hsym _ _ _ _ _ _ _ _ _ h12)
    · by_cases hr12 : s1 ≤ s2
      · rw [← gridDualVal_swapR01, ← gridDualVal_swapR12]
        exact hrow_sorted c10 c11 c12 c20 c21 c22 c00 c01 c02 hr12 (by omega) (by omega)
          (all12_swapR12 validLine hsym _ _ _ _ _ _ _ _ _ (all12_swapR01 validLine hsym _ _ _ _ _ _ _ _ _ h12))
      · rw [← gridDualVal_swapR01, ← gridDualVal_swapR12, ← gridDualVal_swapR01]
        exact hrow_sorted c20 c21 c22 c10 c11 c12 c00 c01 c02 (by omega) (by omega) (by omega)
          (all12_swapR01 validLine hsym _ _ _ _ _ _ _ _ _
            (all12_swapR12 validLine hsym _ _ _ _ _ _ _ _ _
              (all12_swapR01 validLine hsym _ _ _ _ _ _ _ _ _ h12)))

end CapSetFlag
