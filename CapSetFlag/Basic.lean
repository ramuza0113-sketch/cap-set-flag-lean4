module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

/-!
# Cap Sets over `𝔽₃ⁿ` and Pure Integer Cubic 3-AP Factorization

This module establishes the foundational definitions of cap sets in `𝔽₃ⁿ`
(`Fin n → ZMod 3`), matching `LeapsInBounds.CapSet` definitionally (`Iff.rfl`),
together with:
1. Characterization of zero-sum ordered triples in a cap set (`x + y + z = 0 ↔ x = y ∧ y = z`),
2. Exact cardinality `|{(x, y, z) ∈ s³ : x + y + z = 0}| = |s|`, and
3. The pure integer polynomial factorization of the cubic 3-term arithmetic-progression
   kernel `3 (a₀³ + a₁³ + a₂³ + 6 a₀ a₁ a₂) - (a₀ + a₁ + a₂)³ = (2a₀-a₁-a₂)(2a₁-a₀-a₂)(2a₂-a₀-a₁)`,
   eliminating complex cube roots of unity `ω` and Fourier transforms completely.
-/

@[expose] public section

namespace CapSetFlag

open Finset

/-- Points in affine `n`-space `𝔽₃ⁿ = AG(n, 3)`. -/
abbrev Point (n : ℕ) := Fin n → ZMod 3

/-- `s` is a cap set in `𝔽₃ⁿ`: no three distinct points of `s` sum to zero.
Matches `LeapsInBounds.CapSet.IsCap` identically. -/
def IsCap {n : ℕ} (s : Finset (Point n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0

/-- `r(n) ≥ L`: some cap set in `𝔽₃ⁿ` has at least `L` points.
Matches `LeapsInBounds.CapSet.LowerBound` identically. -/
def LowerBound (n L : ℕ) : Prop :=
  ∃ s : Finset (Point n), IsCap s ∧ L ≤ s.card

/-- `r(n) ≤ L`: every cap set in `𝔽₃ⁿ` has at most `L` points.
Matches `LeapsInBounds.CapSet.UpperBound` identically. -/
def UpperBound (n L : ℕ) : Prop :=
  ∀ s : Finset (Point n), IsCap s → s.card ≤ L

/-- Sanity check: any lower bound is at most any upper bound. -/
theorem LowerBound.le_of_upperBound {n k L : ℕ} (hl : LowerBound n k)
    (hu : UpperBound n L) : k ≤ L := by
  obtain ⟨s, hs, hk⟩ := hl
  have h := hu s hs
  omega

/-- Every element `a : ZMod 3` satisfies `a + a + a = 0`. -/
lemma zmod3_add_self_three (a : ZMod 3) : a + a + a = 0 := by
  revert a; decide

/-- Three pairwise distinct elements of `ZMod 3` sum to zero. -/
lemma zmod3_sum_distinct :
    ∀ a b c : ZMod 3, a ≠ b → a ≠ c → b ≠ c → a + b + c = 0 := by
  decide

/-- In `ZMod 3`, `a + a + c = 0` forces `c = a`. -/
lemma zmod3_eq_of_two_add_eq_zero :
    ∀ a c : ZMod 3, a + a + c = 0 → c = a := by
  decide

/-- Every point `x : Point n` satisfies `x + x + x = 0`. -/
lemma point_add_self_three {n : ℕ} (x : Point n) : x + x + x = 0 := by
  funext i
  exact zmod3_add_self_three (x i)

/-- In `𝔽₃ⁿ`, if two terms of `x + y + z = 0` coincide, all three coincide. -/
lemma point_eq_of_two_eq_sum_zero {n : ℕ} {x z : Point n} (h : x + x + z = 0) : z = x := by
  funext i
  exact zmod3_eq_of_two_add_eq_zero (x i) (z i) (congrFun h i)

/-- Fundamental zero-sum characterization in a cap set:
for `x, y, z ∈ s`, `x + y + z = 0` holds if and only if `x = y ∧ y = z`. -/
theorem cap_sum_three_eq_zero_iff {n : ℕ} {s : Finset (Point n)} (hs : IsCap s)
    {x y z : Point n} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    x + y + z = 0 ↔ x = y ∧ y = z := by
  constructor
  · intro hsum
    by_cases hxy : x = y
    · subst hxy
      exact ⟨rfl, (point_eq_of_two_eq_sum_zero hsum).symm⟩
    · by_cases hxz : x = z
      · subst hxz
        have h' : x + x + y = 0 := by
          calc x + x + y = x + y + x := by funext i; simp only [Pi.add_apply]; ring
            _ = 0 := hsum
        exact absurd (point_eq_of_two_eq_sum_zero h').symm hxy
      · by_cases hyz : y = z
        · subst hyz
          have h' : y + y + x = 0 := by
            calc y + y + x = x + y + y := by funext i; simp only [Pi.add_apply]; ring
              _ = 0 := hsum
          exact absurd (point_eq_of_two_eq_sum_zero h') hxy
        · exact absurd hsum (hs x hx y hy z hz hxy hxz hyz)
  · rintro ⟨rfl, rfl⟩
    exact point_add_self_three x

/-- In any cap set `s ⊆ 𝔽₃ⁿ`, the number of ordered triples `(x, y, z) ∈ s³` with
`x + y + z = 0` equals `s.card`. -/
theorem card_zero_sum_triples_eq_card {n : ℕ} {s : Finset (Point n)} (hs : IsCap s) :
    ((s ×ˢ (s ×ˢ s)).filter (fun t => t.1 + t.2.1 + t.2.2 = 0)).card = s.card := by
  have h_eq : (s ×ˢ (s ×ˢ s)).filter (fun t => t.1 + t.2.1 + t.2.2 = 0) =
      s.image (fun x => (x, (x, x))) := by
    ext ⟨x, y, z⟩
    simp only [mem_filter, mem_product, mem_image]
    constructor
    · rintro ⟨⟨hx, hy, hz⟩, h0⟩
      obtain ⟨rfl, rfl⟩ := (cap_sum_three_eq_zero_iff hs hx hy hz).mp h0
      exact ⟨x, hx, rfl⟩
    · rintro ⟨w, hw, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, h23⟩
      rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
      exact ⟨⟨hw, hw, hw⟩, point_add_self_three w⟩
  rw [h_eq, card_image_of_injective]
  intro a b hab
  exact (Prod.mk.inj hab).1

/-- The pure integer cubic 3-AP polynomial `ϕ₃(a₀, a₁, a₂) = (2a₀-a₁-a₂)(2a₁-a₀-a₂)(2a₂-a₀-a₁)`. -/
def phi3 (a0 a1 a2 : ℤ) : ℤ :=
  (2 * a0 - a1 - a2) * (2 * a1 - a0 - a2) * (2 * a2 - a0 - a1)

/-- Pure Integer Cubic Factorization Identity:
`3 (a₀³ + a₁³ + a₂³ + 6 a₀ a₁ a₂) - (a₀ + a₁ + a₂)³ = ϕ₃(a₀, a₁, a₂)` in `ℤ[a₀, a₁, a₂]`. -/
theorem cubic_3ap_factorization (a0 a1 a2 : ℤ) :
    3 * (a0 ^ 3 + a1 ^ 3 + a2 ^ 3 + 6 * a0 * a1 * a2) - (a0 + a1 + a2) ^ 3 =
      phi3 a0 a1 a2 := by
  unfold phi3
  ring

/-- Cross-row 9-line collinear count polynomial on a `3 × 3` grid `c`:
counts ordered triples `(x, y, z)` choosing one point from row 0, one from row 1,
one from row 2 whose column indices sum to `0 mod 3`. -/
def crossCubic3x3 (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℤ) : ℤ :=
  c00 * (c10 * c20 + c11 * c22 + c12 * c21) +
  c01 * (c10 * c22 + c11 * c21 + c12 * c20) +
  c02 * (c10 * c21 + c11 * c20 + c12 * c22)

end CapSetFlag
