module

public import CapSetFlag.HyperplaneIdentities
public import Mathlib.Data.Finset.Union

/-!
# General Codimension-2 12-Line Affine-Plane Flag Identities & Farkas Hierarchy (`∀ n`)

For any dimension `n ≥ 0` and any cap set `s ⊆ 𝔽₃^(n+2)` of size `M = s.card`:
1. Every ordered pair of linearly independent functionals `(α, β) ∈ indepPairs (n + 2)`
   (`|indepPairs (n + 2)| = (3^(n+2) - 1)(3^(n+2) - 3)`) partitions `s` into a `3 × 3`
   coset-cardinality grid `c_{i,j} = (cell s α β i j).card`.
2. Under the `GL₂(𝔽₃)` symmetries `(α, β) ↦ (α, β), (β, α), (α + (β + β), β), (α + β, β)`,
   **all 12 affine lines** of `c` arise as hyperplane triples of `(n+1)`-cap slices of `s`,
   hence inherit any symmetric `(n+1)`-cap hyperplane predicate `validLine`.
3. Summing over `β ∈ extDuals α` (`3^(n+2) - 3` extensions of a fixed nonzero `α`) yields
   exact integer identities coupling the codimension-2 grids to the hyperplane slice counts
   `(a₀(α), a₁(α), a₂(α))`:
   - **Row Quadratic Identity (`row_quadratic_sum`)**,
   - **Row Cubic Identity (`row_cubic_sum`)**,
   - **Cross-Row 9-Line Cubic Identity (`cross_cubic_sum`)**.
4. Combining these with the `GL₂(𝔽₃)` pencil bijections yields the **General Constant-Sum
   12-Line Flag Farkas Bounding Theorem (`codim2_flag_farkas_upperBound`)** for arbitrary `n`.
-/

@[expose] public section

namespace CapSetFlag

open Finset

lemma dot_add_left {m : ℕ} (α β x : Point m) :
    dot (α + β) x = dot α x + dot β x := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

/-- Linear independence of `(α, β)` over `𝔽₃`: `α ≠ 0` and `β ∉ {0, α, 2α}`. -/
def IsIndepPair {m : ℕ} (α β : Point m) : Prop :=
  α ≠ 0 ∧ β ≠ 0 ∧ β ≠ α ∧ β ≠ α + α

instance instDecidableIsIndepPair {m : ℕ} (α β : Point m) : Decidable (IsIndepPair α β) := by
  unfold IsIndepPair
  infer_instance

/-- The `3^m - 3` functionals linearly independent of a fixed `α ≠ 0`. -/
def extDuals {m : ℕ} (α : Point m) : Finset (Point m) :=
  ((univ.erase 0).erase α).erase (α + α)

/-- All ordered linearly independent pairs `(α, β)` in `𝔽₃ᵐ`. -/
def indepPairs (m : ℕ) : Finset (Point m × Point m) :=
  (univ ×ˢ univ).filter (fun p => IsIndepPair p.1 p.2)

/-- Codimension-2 coset intersection `{x ∈ s : dot α x = i ∧ dot β x = j}`. -/
def cell {m : ℕ} (s : Finset (Point m)) (α β : Point m) (i j : ZMod 3) : Finset (Point m) :=
  s.filter (fun x => dot α x = i ∧ dot β x = j)

/-- Integer cardinality of `cell s α β i j`. -/
def cellZ {m : ℕ} (s : Finset (Point m)) (α β : Point m) (i j : ZMod 3) : ℤ :=
  (cell s α β i j).card

lemma point_two_add_self {m : ℕ} (α : Point m) : α + (α + α) = 0 := by
  calc α + (α + α) = α + α + α := by funext i; simp only [Pi.add_apply]; ring
    _ = 0 := point_add_self_three α

lemma point_double_eq_neg {m : ℕ} (α : Point m) : α + α = -α := by
  funext i
  simp only [Pi.add_apply, Pi.neg_apply]
  exact (by decide : ∀ a : ZMod 3, a + a = -a) (α i)

lemma point_double_ne_zero {m : ℕ} {α : Point m} (hα : α ≠ 0) : α + α ≠ 0 := by
  intro h
  apply hα
  rw [point_double_eq_neg, neg_eq_zero] at h
  exact h

lemma point_double_ne_self {m : ℕ} {α : Point m} (hα : α ≠ 0) : α + α ≠ α := by
  intro h
  have h0 : α + (α + α) = 0 := point_two_add_self α
  rw [h] at h0
  exact point_double_ne_zero hα h0

lemma mem_extDuals {m : ℕ} {α β : Point m} :
    β ∈ extDuals α ↔ β ≠ 0 ∧ β ≠ α ∧ β ≠ α + α := by
  simp only [extDuals, mem_erase, mem_univ, and_true]
  tauto

lemma card_extDuals {m : ℕ} {α : Point m} (hα : α ≠ 0) :
    (extDuals α).card = 3 ^ m - 3 := by
  unfold extDuals
  have h1 : α ∈ (univ : Finset (Point m)).erase 0 := mem_erase.mpr ⟨hα, mem_univ α⟩
  have h2 : α + α ∈ ((univ : Finset (Point m)).erase 0).erase α := by
    refine mem_erase.mpr ⟨point_double_ne_self hα, mem_erase.mpr ⟨point_double_ne_zero hα, mem_univ _⟩⟩
  rw [card_erase_of_mem h2, card_erase_of_mem h1, card_nonZeroDuals]
  omega

lemma cast_card_extDuals (n : ℕ) {α : Point (n + 2)} (hα : α ≠ 0) :
    ((extDuals α).card : ℤ) = 3 * (3 ^ (n + 1) - 1) := by
  rw [card_extDuals hα]
  have h3 : 3 ≤ 3 ^ (n + 2) := by
    calc 3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Int.ofNat_sub h3]
  push_cast
  ring

lemma indepPairs_eq_biUnion (m : ℕ) :
    indepPairs m = (univ.erase (0 : Point m)).biUnion
      (fun α => (extDuals α).image (fun β => (α, β))) := by
  ext ⟨α, β⟩
  constructor
  · intro hp
    have h := (mem_filter.mp hp).2
    rcases h with ⟨hα, hβ0, hβα, hβ2⟩
    refine mem_biUnion.mpr ⟨α, mem_erase.mpr ⟨hα, mem_univ α⟩, ?_⟩
    exact mem_image.mpr ⟨β, mem_extDuals.mpr ⟨hβ0, hβα, hβ2⟩, rfl⟩
  · intro hp
    obtain ⟨α', hα', hβ'⟩ := mem_biUnion.mp hp
    obtain ⟨β', hβm, heq⟩ := mem_image.mp hβ'
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rcases mem_extDuals.mp hβm with ⟨hβ0, hβα, hβ2⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
      (mem_erase.mp hα').1, hβ0, hβα, hβ2⟩

theorem card_indepPairs (m : ℕ) :
    (indepPairs m).card = (3 ^ m - 1) * (3 ^ m - 3) := by
  rw [indepPairs_eq_biUnion, card_biUnion]
  · have hconst : ∀ α ∈ univ.erase (0 : Point m),
        ((extDuals α).image (fun β => (α, β))).card = 3 ^ m - 3 := by
      intro α hα
      rw [card_image_of_injective _ fun b1 b2 h => (Prod.mk.inj h).2]
      exact card_extDuals (mem_erase.mp hα).1
    rw [sum_congr rfl hconst, sum_const, card_nonZeroDuals, smul_eq_mul]
  · intro α1 _ α2 _ hne
    simp only [Function.onFun, disjoint_left]
    intro p hp1 hp2
    obtain ⟨β1, _, rfl⟩ := mem_image.mp hp1
    obtain ⟨β2, _, heq⟩ := mem_image.mp hp2
    exact hne (Prod.mk.inj heq).1.symm

lemma cast_card_indepPairs (n : ℕ) :
    ((indepPairs (n + 2)).card : ℤ) = (3 ^ (n + 2) - 1) * (3 ^ (n + 2) - 3) := by
  rw [card_indepPairs]
  have h1 : 1 ≤ 3 ^ (n + 2) := Nat.one_le_pow (n + 2) 3 (by decide)
  have h3 : 3 ≤ 3 ^ (n + 2) := by
    calc 3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  push_cast [Int.ofNat_sub h1, Int.ofNat_sub h3]
  rfl

lemma sum_indepPairs {m : ℕ} {M : Type*} [AddCommMonoid M] (f : Point m → Point m → M) :
    ∑ p ∈ indepPairs m, f p.1 p.2 =
      ∑ α ∈ univ.erase (0 : Point m), ∑ β ∈ extDuals α, f α β := by
  rw [indepPairs_eq_biUnion, sum_biUnion]
  · refine sum_congr rfl fun α _ => ?_
    rw [sum_image fun b1 _ b2 _ h => (Prod.mk.inj h).2]
  · intro α1 _ α2 _ hne
    simp only [Function.onFun, disjoint_left]
    intro p hp1 hp2
    obtain ⟨β1, _, rfl⟩ := mem_image.mp hp1
    obtain ⟨β2, _, heq⟩ := mem_image.mp hp2
    exact hne (Prod.mk.inj heq).1.symm

/-- `GL₂(𝔽₃)` swap symmetry `(α, β) ↦ (β, α)` preserves `IsIndepPair`. -/
lemma isIndepPair_swap {m : ℕ} {α β : Point m} (h : IsIndepPair α β) :
    IsIndepPair β α := by
  rcases h with ⟨hα, hβ, h1, h2⟩
  refine ⟨hβ, hα, h1.symm, ?_⟩
  intro ha
  apply h2
  rw [ha, point_double_eq_neg, point_double_eq_neg, neg_neg]

/-- `GL₂(𝔽₃)` shear symmetry `(α, β) ↦ (α + β, β)` has order 3 and preserves `IsIndepPair`. -/
lemma isIndepPair_shear {m : ℕ} {α β : Point m} (h : IsIndepPair α β) :
    IsIndepPair (α + β) β := by
  rcases h with ⟨hα, hβ, h1, h2⟩
  refine ⟨?_, hβ, ?_, ?_⟩
  · intro hab
    apply h2
    funext i
    have hi := congrFun hab i
    simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
    exact (by decide : ∀ a b : ZMod 3, a + b = 0 → b = a + a) (α i) (β i) hi
  · intro hba
    apply hα
    funext i
    have hi := congrFun hba i
    simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
    exact (by decide : ∀ a b : ZMod 3, b = a + b → a = 0) (α i) (β i) hi
  · intro hb2
    apply h1
    funext i
    have hi := congrFun hb2 i
    simp only [Pi.add_apply] at hi ⊢
    exact (by decide : ∀ a b : ZMod 3, b = (a + b) + (a + b) → b = a) (α i) (β i) hi

lemma isIndepPair_shear2 {m : ℕ} {α β : Point m} (h : IsIndepPair α β) :
    IsIndepPair (α + (β + β)) β := by
  have h' := isIndepPair_shear (isIndepPair_shear h)
  have heq : α + β + β = α + (β + β) := by funext i; simp only [Pi.add_apply]; ring
  rwa [heq] at h'

lemma sum_indepPairs_swap {m : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Point m → Point m → M) :
    ∑ p ∈ indepPairs m, F p.2 p.1 = ∑ p ∈ indepPairs m, F p.1 p.2 := by
  refine sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨α, β⟩ hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
      isIndepPair_swap (mem_filter.mp hp).2⟩
  · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
  · intro ⟨α, β⟩ hp
    exact ⟨(β, α), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
      isIndepPair_swap (mem_filter.mp hp).2⟩, rfl⟩

lemma sum_indepPairs_shear {m : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Point m → Point m → M) :
    ∑ p ∈ indepPairs m, F (p.1 + p.2) p.2 = ∑ p ∈ indepPairs m, F p.1 p.2 := by
  refine sum_nbij (fun p => (p.1 + p.2, p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨α, β⟩ hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
      isIndepPair_shear (mem_filter.mp hp).2⟩
  · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    rcases Prod.mk.inj h with ⟨hab, rfl⟩
    exact Prod.ext (add_right_cancel hab) rfl
  · intro ⟨α, β⟩ hp
    refine ⟨(α + (β + β), β), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
      isIndepPair_shear2 (mem_filter.mp hp).2⟩, ?_⟩
    refine Prod.ext ?_ rfl
    funext i
    simp only [Pi.add_apply]
    exact (by decide : ∀ a b : ZMod 3, a + (b + b) + b = a) (α i) (β i)

lemma sum_indepPairs_shear2 {m : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Point m → Point m → M) :
    ∑ p ∈ indepPairs m, F (p.1 + (p.2 + p.2)) p.2 = ∑ p ∈ indepPairs m, F p.1 p.2 := by
  calc ∑ p ∈ indepPairs m, F (p.1 + (p.2 + p.2)) p.2
      = ∑ p ∈ indepPairs m, F (p.1 + p.2 + p.2) p.2 := by
          refine sum_congr rfl fun p _ => ?_
          have h : p.1 + (p.2 + p.2) = p.1 + p.2 + p.2 := by funext i; simp only [Pi.add_apply]; ring
          rw [h]
    _ = ∑ p ∈ indepPairs m, F (p.1 + p.2) p.2 :=
          sum_indepPairs_shear (fun a b => F (a + b) b)
    _ = ∑ p ∈ indepPairs m, F p.1 p.2 :=
          sum_indepPairs_shear F

/-- Cell transformation rules under the four parallel pencils. -/
lemma cell_swap {m : ℕ} (s : Finset (Point m)) (α β : Point m) (i j : ZMod 3) :
    cell s β α i j = cell s α β j i := by
  ext x; simp only [cell, mem_filter]; tauto

lemma cell_shear {m : ℕ} (s : Finset (Point m)) (α β : Point m) (i j : ZMod 3) :
    cell s (α + β) β i j = cell s α β (i - j) j := by
  ext x
  simp only [cell, mem_filter, dot_add_left]
  constructor
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, ?_, h2⟩
    rw [← h1, h2]; ring
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, ?_, h2⟩
    rw [h1, h2]; ring

lemma cell_shear2 {m : ℕ} (s : Finset (Point m)) (α β : Point m) (i j : ZMod 3) :
    cell s (α + (β + β)) β i j = cell s α β (i + j) j := by
  ext x
  simp only [cell, mem_filter, dot_add_left]
  constructor
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, ?_, h2⟩
    rw [← h2]
    exact (by decide : ∀ a b i : ZMod 3, a + (b + b) = i → a = i + b) (dot α x) (dot β x) i h1
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, ?_, h2⟩
    rw [h1, h2]
    exact (by decide : ∀ b i : ZMod 3, (i + b) + (b + b) = i) j i

lemma cell_row_sum {m : ℕ} (s : Finset (Point m)) (α β : Point m) (i : ZMod 3) :
    (cell s α β i 0).card + (cell s α β i 1).card + (cell s α β i 2).card =
      (fiber s α i).card := by
  have h := sum_card_fiberwise_eq_card_filter (fiber s α i) (univ : Finset (ZMod 3)) (fun x => dot β x)
  rw [sum_zmod3] at h
  have hcell (j : ZMod 3) : (fiber s α i).filter (fun x => dot β x = j) = cell s α β i j := by
    ext x; simp only [fiber, cell, mem_filter]; tauto
  simpa [hcell] using h

lemma cellZ_row_sum {m : ℕ} (s : Finset (Point m)) (α β : Point m) (i : ZMod 3) :
    cellZ s α β i 0 + cellZ s α β i 1 + cellZ s α β i 2 = fiberZ s α i := by
  unfold cellZ fiberZ
  exact_mod_cast cell_row_sum s α β i

theorem cell_grid_sum {m : ℕ} (s : Finset (Point m)) (α β : Point m) :
    ((cell s α β 0 0).card + (cell s α β 0 1).card + (cell s α β 0 2).card) +
    ((cell s α β 1 0).card + (cell s α β 1 1).card + (cell s α β 1 2).card) +
    ((cell s α β 2 0).card + (cell s α β 2 1).card + (cell s α β 2 2).card) = s.card := by
  rw [cell_row_sum, cell_row_sum, cell_row_sum, fiber_card_sum]

/-- Exact count of `β ∈ extDuals α` orthogonal to `v ≠ 0` when `dot α v = 0`: `3^(n+1) - 3`. -/
lemma card_orthog_extDuals {n : ℕ} {α v : Point (n + 2)}
    (hα : α ≠ 0) (hv : v ≠ 0) (hαv : dot α v = 0) :
    ((extDuals α).filter (fun β => dot β v = 0)).card = 3 ^ (n + 1) - 3 := by
  let S := univ.filter (fun β : Point (n + 2) => dot β v = 0)
  have hS : S.card = 3 ^ (n + 1) := card_orthog_duals hv
  have hfilt : (extDuals α).filter (fun β => dot β v = 0) =
      ((S.erase 0).erase α).erase (α + α) := by
    ext β
    simp only [extDuals, S, mem_filter, mem_erase, mem_univ, true_and]
    tauto
  have h0S : (0 : Point (n + 2)) ∈ S := mem_filter.mpr ⟨mem_univ 0, dot_zero_left v⟩
  have hαS : α ∈ S.erase 0 := mem_erase.mpr ⟨hα, mem_filter.mpr ⟨mem_univ α, hαv⟩⟩
  have h2S : α + α ∈ (S.erase 0).erase α := by
    refine mem_erase.mpr ⟨point_double_ne_self hα, mem_erase.mpr ⟨point_double_ne_zero hα, ?_⟩⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [dot_add_left, hαv, add_zero]
  rw [hfilt, card_erase_of_mem h2S, card_erase_of_mem hαS, card_erase_of_mem h0S, hS]
  omega

lemma cast_card_orthog_extDuals {n : ℕ} {α v : Point (n + 2)}
    (hα : α ≠ 0) (hv : v ≠ 0) (hαv : dot α v = 0) :
    (((extDuals α).filter (fun β => dot β v = 0)).card : ℤ) = 3 * (3 ^ n - 1) := by
  rw [card_orthog_extDuals hα hv hαv]
  have h3 : 3 ≤ 3 ^ (n + 1) := by
    calc 3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Int.ofNat_sub h3]
  push_cast
  ring

/-- Row Quadratic Identity on fiber `i`:
`∑_{β ∈ extDuals α} (c_{i,0}² + c_{i,1}² + c_{i,2}²) = 3 ((3^n - 1) a_i² + 2 · 3^n a_i)`. -/
theorem row_quadratic_sum {n : ℕ} (s : Finset (Point (n + 2)))
    {α : Point (n + 2)} (hα : α ≠ 0) (i : ZMod 3) :
    ∑ β ∈ extDuals α, (cellZ s α β i 0 ^ 2 + cellZ s α β i 1 ^ 2 + cellZ s α β i 2 ^ 2) =
      3 * ((3 ^ n - 1 : ℤ) * fiberZ s α i ^ 2 + 2 * (3 ^ n : ℤ) * fiberZ s α i) := by
  let u := fiber s α i
  have hcell_eq (β : Point (n + 2)) (j : ZMod 3) : cellZ s α β i j = fiberZ u β j := by
    unfold cellZ fiberZ cell fiber u
    congr 2
    ext x; simp only [fiber, mem_filter]; tauto
  simp_rw [hcell_eq]
  have hlhs : ∑ β ∈ extDuals α, (fiberZ u β 0 ^ 2 + fiberZ u β 1 ^ 2 + fiberZ u β 2 ^ 2) =
      ∑ p ∈ u ×ˢ u, (((extDuals α).filter (fun β => dot β (p.1 - p.2) = 0)).card : ℤ) := by
    calc ∑ β ∈ extDuals α, (fiberZ u β 0 ^ 2 + fiberZ u β 1 ^ 2 + fiberZ u β 2 ^ 2)
        = ∑ β ∈ extDuals α, (((u ×ˢ u).filter (fun p => dot β p.1 = dot β p.2)).card : ℤ) := by
            refine sum_congr rfl fun β _ => (card_same_fiber_pairs u β).symm
      _ = ∑ β ∈ extDuals α, ∑ p ∈ u ×ˢ u, (if dot β p.1 = dot β p.2 then (1 : ℤ) else 0) := by
            refine sum_congr rfl fun β _ => by simp [sum_boole]
      _ = ∑ p ∈ u ×ˢ u, ∑ β ∈ extDuals α, (if dot β (p.1 - p.2) = 0 then (1 : ℤ) else 0) := by
            rw [sum_comm]
            refine sum_congr rfl fun p _ => sum_congr rfl fun β _ => ?_
            simp [dot_sub_right, sub_eq_zero]
      _ = ∑ p ∈ u ×ˢ u, (((extDuals α).filter (fun β => dot β (p.1 - p.2) = 0)).card : ℤ) := by
            refine sum_congr rfl fun p _ => by simp [sum_boole]
  rw [hlhs]
  have hsplit : ∑ p ∈ u ×ˢ u, (((extDuals α).filter (fun β => dot β (p.1 - p.2) = 0)).card : ℤ) =
      ∑ p ∈ u ×ˢ u, (3 * (3 ^ n - 1 : ℤ) + if p.1 = p.2 then 6 * (3 ^ n : ℤ) else 0) := by
    refine sum_congr rfl fun p hp => ?_
    by_cases heq : p.1 = p.2
    · simp only [heq, sub_self, ↓reduceIte]
      have hall : (extDuals α).filter (fun β => dot β 0 = 0) = extDuals α :=
        filter_true_of_mem fun β _ => dot_zero_right β
      rw [hall, cast_card_extDuals n hα]
      ring
    · simp only [heq, ↓reduceIte, add_zero]
      rcases mem_product.mp hp with ⟨hp1, hp2⟩
      have hα0 : dot α (p.1 - p.2) = 0 := by
        rw [dot_sub_right, (mem_filter.mp hp1).2, (mem_filter.mp hp2).2, sub_self]
      exact cast_card_orthog_extDuals hα (sub_ne_zero.mpr heq) hα0
  rw [hsplit, sum_add_distrib, sum_const, sum_ite, sum_const, sum_const_zero, add_zero]
  have hdiag : ((u ×ˢ u).filter (fun p => p.1 = p.2)).card = u.card := by
    have heq : (u ×ˢ u).filter (fun p => p.1 = p.2) = u.image (fun x => (x, x)) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, mem_image]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨w, hw, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨⟨hw, hw⟩, rfl⟩
    rw [heq, card_image_of_injective _ fun a b h => (Prod.mk.inj h).1]
  simp only [card_product, hdiag, nsmul_eq_mul]
  unfold fiberZ u
  push_cast
  ring

/-- Row Cubic Identity on fiber `i`:
`∑_{β ∈ extDuals α} ϕ₃(c_{i,0}, c_{i,1}, c_{i,2}) = 6 (3^(n+1) a_i - a_i³)`. -/
theorem row_cubic_sum {n : ℕ} {s : Finset (Point (n + 2))} (hs : IsCap s)
    {α : Point (n + 2)} (hα : α ≠ 0) (i : ZMod 3) :
    ∑ β ∈ extDuals α, phi3 (cellZ s α β i 0) (cellZ s α β i 1) (cellZ s α β i 2) =
      6 * ((3 ^ (n + 1) : ℤ) * fiberZ s α i - fiberZ s α i ^ 3) := by
  let u := fiber s α i
  have hu : IsCap u := fun x hx y hy z hz =>
    hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
  have hcell_eq (β : Point (n + 2)) (j : ZMod 3) : cellZ s α β i j = fiberZ u β j := by
    unfold cellZ fiberZ cell fiber u
    congr 2
    ext x; simp only [fiber, mem_filter]; tauto
  simp_rw [hcell_eq]
  have hN0 : ∑ β ∈ extDuals α,
      (fiberZ u β 0 ^ 3 + fiberZ u β 1 ^ 3 + fiberZ u β 2 ^ 3 +
        6 * fiberZ u β 0 * fiberZ u β 1 * fiberZ u β 2) =
      3 * ((3 ^ n - 1 : ℤ) * (u.card : ℤ) ^ 3 + 2 * (3 ^ n : ℤ) * (u.card : ℤ)) := by
    calc ∑ β ∈ extDuals α, (fiberZ u β 0 ^ 3 + fiberZ u β 1 ^ 3 + fiberZ u β 2 ^ 3 +
          6 * fiberZ u β 0 * fiberZ u β 1 * fiberZ u β 2)
        = ∑ β ∈ extDuals α, (((u ×ˢ (u ×ˢ u)).filter (fun t => dot β (t.1 + t.2.1 + t.2.2) = 0)).card : ℤ) := by
            refine sum_congr rfl fun β _ => (card_zero_dot_triples u β).symm
      _ = ∑ β ∈ extDuals α, ∑ t ∈ u ×ˢ (u ×ˢ u), (if dot β (t.1 + t.2.1 + t.2.2) = 0 then (1 : ℤ) else 0) := by
            refine sum_congr rfl fun β _ => by simp [sum_boole]
      _ = ∑ t ∈ u ×ˢ (u ×ˢ u), ∑ β ∈ extDuals α, (if dot β (t.1 + t.2.1 + t.2.2) = 0 then (1 : ℤ) else 0) := by
            rw [sum_comm]
      _ = ∑ t ∈ u ×ˢ (u ×ˢ u), (((extDuals α).filter (fun β => dot β (t.1 + t.2.1 + t.2.2) = 0)).card : ℤ) := by
            refine sum_congr rfl fun t _ => by simp [sum_boole]
      _ = ∑ t ∈ u ×ˢ (u ×ˢ u),
            (3 * (3 ^ n - 1 : ℤ) + if t.1 + t.2.1 + t.2.2 = 0 then 6 * (3 ^ n : ℤ) else 0) := by
            refine sum_congr rfl fun t ht => ?_
            by_cases h0 : t.1 + t.2.1 + t.2.2 = 0
            · simp only [h0, ↓reduceIte]
              have hall : (extDuals α).filter (fun β => dot β 0 = 0) = extDuals α :=
                filter_true_of_mem fun β _ => dot_zero_right β
              rw [hall, cast_card_extDuals n hα]
              ring
            · simp only [h0, ↓reduceIte, add_zero]
              rcases mem_product.mp ht with ⟨ht1, ht23⟩
              rcases mem_product.mp ht23 with ⟨ht2, ht3⟩
              have hα0 : dot α (t.1 + t.2.1 + t.2.2) = 0 := by
                rw [dot_add_right, dot_add_right,
                  (mem_filter.mp ht1).2, (mem_filter.mp ht2).2, (mem_filter.mp ht3).2]
                exact zmod3_add_self_three i
              exact cast_card_orthog_extDuals hα h0 hα0
      _ = 3 * ((3 ^ n - 1 : ℤ) * (u.card : ℤ) ^ 3 + 2 * (3 ^ n : ℤ) * (u.card : ℤ)) := by
            rw [sum_add_distrib, sum_const, sum_ite, sum_const, sum_const_zero, add_zero]
            rw [card_zero_sum_triples_eq_card hu]
            simp only [card_product, nsmul_eq_mul]
            push_cast
            ring
  have hterm : ∀ β ∈ extDuals α,
      phi3 (fiberZ u β 0) (fiberZ u β 1) (fiberZ u β 2) =
        3 * (fiberZ u β 0 ^ 3 + fiberZ u β 1 ^ 3 + fiberZ u β 2 ^ 3 +
          6 * fiberZ u β 0 * fiberZ u β 1 * fiberZ u β 2) - (u.card : ℤ) ^ 3 := by
    intro β _
    rw [← cubic_3ap_factorization, fiberZ_sum]
  rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum, hN0, sum_const]
  simp only [nsmul_eq_mul]
  rw [cast_card_extDuals n hα]
  unfold fiberZ u
  ring

/-- Cross-row 9-line zero-sum triple decomposition for a fixed `(α, β)`. -/
lemma card_cross_zero_dot_triples {m : ℕ} (s : Finset (Point m)) (α β : Point m) :
    (((fiber s α 0 ×ˢ (fiber s α 1 ×ˢ fiber s α 2)).filter
      (fun t => dot β (t.1 + t.2.1 + t.2.2) = 0)).card : ℤ) =
      crossCubic3x3
        (cellZ s α β 0 0) (cellZ s α β 0 1) (cellZ s α β 0 2)
        (cellZ s α β 1 0) (cellZ s α β 1 1) (cellZ s α β 1 2)
        (cellZ s α β 2 0) (cellZ s α β 2 1) (cellZ s α β 2 2) := by
  let B := (fiber s α 0 ×ˢ (fiber s α 1 ×ˢ fiber s α 2)).filter
    (fun t => dot β (t.1 + t.2.1 + t.2.2) = 0)
  let Z3 := ((univ : Finset (ZMod 3)) ×ˢ ((univ : Finset (ZMod 3)) ×ˢ (univ : Finset (ZMod 3)))).filter
    (fun u => u.1 + u.2.1 + u.2.2 = 0)
  let lvl (t : Point m × (Point m × Point m)) : ZMod 3 × (ZMod 3 × ZMod 3) :=
    (dot β t.1, (dot β t.2.1, dot β t.2.2))
  have hmaps : ∀ t ∈ B, lvl t ∈ Z3 := by
    intro ⟨x, y, z⟩ ht
    have ht' := mem_filter.mp ht
    simp only [Z3, lvl, mem_filter, mem_product, mem_univ, true_and]
    rw [← dot_add_right, ← dot_add_right]
    exact ht'.2
  have hpart : B.card = ∑ u ∈ Z3, (B.filter (fun t => lvl t = u)).card :=
    card_eq_sum_card_fiberwise hmaps
  have hbox : ∀ u ∈ Z3,
      B.filter (fun t => lvl t = u) =
        cell s α β 0 u.1 ×ˢ (cell s α β 1 u.2.1 ×ˢ cell s α β 2 u.2.2) := by
    intro ⟨u0, u1, u2⟩ hu
    have hu0 : u0 + u1 + u2 = 0 := (mem_filter.mp hu).2
    ext ⟨x, y, z⟩
    simp only [B, lvl, fiber, cell, mem_filter, mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨hx, hx0⟩, ⟨hy, hy1⟩, ⟨hz, hz2⟩⟩, _⟩, rfl, rfl, rfl⟩
      exact ⟨⟨hx, hx0, rfl⟩, ⟨hy, hy1, rfl⟩, ⟨hz, hz2, rfl⟩⟩
    · rintro ⟨⟨hx, hx0, hbx⟩, ⟨hy, hy1, hby⟩, ⟨hz, hz2, hbz⟩⟩
      refine ⟨⟨⟨⟨hx, hx0⟩, ⟨hy, hy1⟩, ⟨hz, hz2⟩⟩, ?_⟩, hbx, hby, hbz⟩
      rw [dot_add_right, dot_add_right, hbx, hby, hbz, hu0]
  have hnat : (B.card : ℤ) =
      ∑ u ∈ Z3, cellZ s α β 0 u.1 * cellZ s α β 1 u.2.1 * cellZ s α β 2 u.2.2 := by
    rw [hpart, Nat.cast_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [hbox u hu, card_product, card_product]
    unfold cellZ
    push_cast
    ring
  rw [hnat]
  have huniv : Z3 =
      {(0, (0, 0)), (0, (1, 2)), (0, (2, 1)),
       (1, (0, 2)), (1, (1, 1)), (1, (2, 0)),
       (2, (0, 1)), (2, (1, 0)), (2, (2, 2))} := by decide
  rw [huniv]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  unfold crossCubic3x3
  ring

/-- Cross-Row 9-Line Cubic Identity (`∀ n`):
`∑_{β ∈ extDuals α} crossCubic3x3(c(α, β)) = 3 (3^n - 1) a₀(α) a₁(α) a₂(α)`. -/
theorem cross_cubic_sum {n : ℕ} {s : Finset (Point (n + 2))} (hs : IsCap s)
    {α : Point (n + 2)} (hα : α ≠ 0) :
    ∑ β ∈ extDuals α,
      crossCubic3x3
        (cellZ s α β 0 0) (cellZ s α β 0 1) (cellZ s α β 0 2)
        (cellZ s α β 1 0) (cellZ s α β 1 1) (cellZ s α β 1 2)
        (cellZ s α β 2 0) (cellZ s α β 2 1) (cellZ s α β 2 2) =
      3 * (3 ^ n - 1 : ℤ) * fiberZ s α 0 * fiberZ s α 1 * fiberZ s α 2 := by
  let P := fiber s α 0 ×ˢ (fiber s α 1 ×ˢ fiber s α 2)
  calc ∑ β ∈ extDuals α,
        crossCubic3x3
          (cellZ s α β 0 0) (cellZ s α β 0 1) (cellZ s α β 0 2)
          (cellZ s α β 1 0) (cellZ s α β 1 1) (cellZ s α β 1 2)
          (cellZ s α β 2 0) (cellZ s α β 2 1) (cellZ s α β 2 2)
      = ∑ β ∈ extDuals α, (((P.filter (fun t => dot β (t.1 + t.2.1 + t.2.2) = 0)).card : ℤ)) := by
          refine sum_congr rfl fun β _ => (card_cross_zero_dot_triples s α β).symm
    _ = ∑ β ∈ extDuals α, ∑ t ∈ P, (if dot β (t.1 + t.2.1 + t.2.2) = 0 then (1 : ℤ) else 0) := by
          refine sum_congr rfl fun β _ => by simp [sum_boole]
    _ = ∑ t ∈ P, ∑ β ∈ extDuals α, (if dot β (t.1 + t.2.1 + t.2.2) = 0 then (1 : ℤ) else 0) := by
          rw [sum_comm]
    _ = ∑ t ∈ P, (((extDuals α).filter (fun β => dot β (t.1 + t.2.1 + t.2.2) = 0)).card : ℤ) := by
          refine sum_congr rfl fun t _ => by simp [sum_boole]
    _ = ∑ _t ∈ P, (3 * (3 ^ n - 1 : ℤ)) := by
          refine sum_congr rfl fun ⟨x, y, z⟩ ht => ?_
          rcases mem_product.mp ht with ⟨hx, hyz⟩
          rcases mem_product.mp hyz with ⟨hy, hz⟩
          have hx0 := (mem_filter.mp hx).2
          have hy1 := (mem_filter.mp hy).2
          have hz2 := (mem_filter.mp hz).2
          have hxy : x ≠ y := fun e => by
            have := hx0.symm.trans (congrArg (dot α) e |>.trans hy1); revert this; decide
          have hxz : x ≠ z := fun e => by
            have := hx0.symm.trans (congrArg (dot α) e |>.trans hz2); revert this; decide
          have hyz' : y ≠ z := fun e => by
            have := hy1.symm.trans (congrArg (dot α) e |>.trans hz2); revert this; decide
          have hsum_ne : x + y + z ≠ 0 :=
            hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z (mem_filter.mp hz).1 hxy hxz hyz'
          have hα0 : dot α (x + y + z) = 0 := by
            rw [dot_add_right, dot_add_right, hx0, hy1, hz2]; decide
          exact cast_card_orthog_extDuals hα hsum_ne hα0
    _ = 3 * (3 ^ n - 1 : ℤ) * fiberZ s α 0 * fiberZ s α 1 * fiberZ s α 2 := by
          rw [sum_const, nsmul_eq_mul]
          simp only [P, card_product]
          unfold fiberZ
          push_cast
          ring

/-- Every row `(cell s α β i 0, cell s α β i 1, cell s α β i 2)` of `(α, β) ∈ indepPairs (n + 2)`
is a permutation of `(fiber s' γ' 0, fiber s' γ' 1, fiber s' γ' 2)` for an `(n+1)`-cap `s'` and
a nonzero functional `γ' ≠ 0`, hence inherits any symmetric `(n+1)`-cap hyperplane predicate. -/
theorem row_inherits_subcap_predicate {n : ℕ}
    (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧
      validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧
      validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (hsub : ∀ (s' : Finset (Point (n + 1))), IsCap s' →
      ∀ γ' : Point (n + 1), γ' ≠ 0 →
        validLine (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true)
    {s : Finset (Point (n + 2))} (hs : IsCap s)
    {α β : Point (n + 2)} (hind : IsIndepPair α β) (i : ZMod 3) :
    validLine (cell s α β i 0).card (cell s α β i 1).card (cell s α β i 2).card = true := by
  obtain ⟨k, hk⟩ := exists_coord_ne_zero hind.1
  let u := fiber s α i
  let proj : Point (n + 2) → Point (n + 1) := k.removeNth
  let s' : Finset (Point (n + 1)) := u.image proj
  have hinj : Set.InjOn proj u := by
    intro x hx y hy hxy
    exact point_eq_of_removeNth_of_dot hk hxy
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hs' : IsCap s' := by
    intro a ha b hb c hc hab hac hbc hsum
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
    apply hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
      (fun e => hab (congrArg proj e)) (fun e => hac (congrArg proj e)) (fun e => hbc (congrArg proj e))
    have hrem0 : k.removeNth (x + y + z) = k.removeNth (0 : Point (n + 2)) := by
      funext j; simpa [proj, Fin.removeNth] using congrFun hsum j
    have hdot0 : dot α (x + y + z) = dot α 0 := by
      rw [dot_add_right, dot_add_right, (mem_filter.mp hx).2, (mem_filter.mp hy).2,
        (mem_filter.mp hz).2, dot_zero_right]
      exact zmod3_add_self_three i
    exact point_eq_of_removeNth_of_dot hk hrem0 hdot0
  let γ' : Point (n + 1) := fun j => β (k.succAbove j) - β k * α k * α (k.succAbove j)
  have hγ' : γ' ≠ 0 := by
    intro h0
    rcases hind with ⟨_, hβ0, hβα, hβ2⟩
    let c := β k * α k
    have hβ_eq : β = fun idx => c * α idx := by
      have hrem_eq : k.removeNth β = k.removeNth (fun idx => c * α idx) := by
        funext j
        have hj : γ' j = 0 := congrFun h0 j
        dsimp [γ', c, Fin.removeNth] at hj ⊢
        exact sub_eq_zero.mp hj
      have hk_eq : β k = (fun idx => c * α idx) k := by
        dsimp [c]
        calc β k = β k * (α k * α k) := by rw [zmod3_mul_self_eq_one (α k) hk, mul_one]
          _ = β k * α k * α k := by ring
      have hins : k.insertNth (β k) (k.removeNth β) =
          k.insertNth ((fun idx => c * α idx) k) (k.removeNth (fun idx => c * α idx)) := by
        rw [hk_eq, hrem_eq]
      simpa using hins
    have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 :=
      (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2) c
    rcases hc_cases with hc0 | hc1 | hc2
    · apply hβ0; rw [hβ_eq]; funext idx; simp [hc0]
    · apply hβα; rw [hβ_eq]; funext idx; simp [hc1]
    · apply hβ2; rw [hβ_eq]; funext idx
      simp only [hc2, Pi.add_apply]
      exact (by decide : ∀ a : ZMod 3, (2 : ZMod 3) * a = a + a) (α idx)
  have hdot_rel : ∀ x ∈ u, dot β x = β k * α k * i + dot γ' (proj x) := by
    intro x hx
    have hxi : dot α x = i := (mem_filter.mp hx).2
    unfold dot at hxi ⊢
    rw [Fin.sum_univ_succAbove _ k] at hxi ⊢
    have hxk : x k = α k * (i - ∑ j : Fin (n + 1), α (k.succAbove j) * x (k.succAbove j)) := by
      have h1 : α k * x k = i - ∑ j : Fin (n + 1), α (k.succAbove j) * x (k.succAbove j) :=
        eq_sub_of_add_eq hxi
      calc x k = (α k * α k) * x k := by rw [zmod3_mul_self_eq_one (α k) hk, one_mul]
        _ = α k * (α k * x k) := by ring
        _ = α k * (i - ∑ j : Fin (n + 1), α (k.succAbove j) * x (k.succAbove j)) := by rw [h1]
    rw [hxk]
    dsimp [γ', proj, Fin.removeNth]
    have hsum_sub : ∑ j : Fin (n + 1),
        (β (k.succAbove j) - β k * α k * α (k.succAbove j)) * x (k.succAbove j) =
        (∑ j : Fin (n + 1), β (k.succAbove j) * x (k.succAbove j)) -
        β k * α k * ∑ j : Fin (n + 1), α (k.succAbove j) * x (k.succAbove j) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => by ring
    rw [hsum_sub]
    ring
  let sh : ZMod 3 := β k * α k * i
  have hcard_rel (j : ZMod 3) : (cell s α β i j).card = (fiber s' γ' (j - sh)).card := by
    have himg : fiber s' γ' (j - sh) = (cell s α β i j).image proj := by
      ext y
      simp only [fiber, s', cell, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        refine ⟨x, ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2, ?_⟩, rfl⟩
        rw [hdot_rel x hx, hy]; ring
      · rintro ⟨x, ⟨hxs, hxa, hxb⟩, rfl⟩
        have hxu : x ∈ u := mem_filter.mpr ⟨hxs, hxa⟩
        refine ⟨⟨x, hxu, rfl⟩, ?_⟩
        have hd := hdot_rel x hxu
        rw [hxb] at hd
        dsimp [sh]
        rw [hd]; ring
    have hinj_cell : Set.InjOn proj (cell s α β i j) := by
      intro x hx y hy hxy
      exact hinj (mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩)
                 (mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1⟩) hxy
    rw [himg, card_image_of_injOn hinj_cell]
  rw [hcard_rel 0, hcard_rel 1, hcard_rel 2]
  have hbase := hsub s' hs' γ' hγ'
  have hsh : sh = 0 ∨ sh = 1 ∨ sh = 2 :=
    (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2) sh
  rcases hsh with h0 | h1 | h2
  · simp only [h0, sub_zero]; exact hbase
  · have e0 : (0 : ZMod 3) - 1 = 2 := by decide
    have e1 : (1 : ZMod 3) - 1 = 0 := by decide
    have e2 : (2 : ZMod 3) - 1 = 1 := by decide
    rw [h1, e0, e1, e2, ← (hsym _ _ _).2.2.2.1]; exact hbase
  · have e0 : (0 : ZMod 3) - 2 = 1 := by decide
    have e1 : (1 : ZMod 3) - 2 = 2 := by decide
    have e2 : (2 : ZMod 3) - 2 = 0 := by decide
    rw [h2, e0, e1, e2, ← (hsym _ _ _).2.2.1]; exact hbase

/-- Sort three natural numbers into nondecreasing order `(u₀, u₁, u₂)`. -/
def sort3 (a b c : ℕ) : ℕ × ℕ × ℕ :=
  if a ≤ b then
    if b ≤ c then (a, b, c) else if a ≤ c then (a, c, b) else (c, a, b)
  else
    if a ≤ c then (b, a, c) else if b ≤ c then (b, c, a) else (c, b, a)

/-- Single-pencil dual contribution on a `3 × 3` grid `(r00..r22)`. -/
def pencilDualVal (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℕ) : ℤ :=
  let a0 := r00 + r01 + r02
  let a1 := r10 + r11 + r12
  let a2 := r20 + r21 + r22
  let T := sort3 a0 a1 a2
  wCnt T +
  wPC T * crossCubic3x3 r00 r01 r02 r10 r11 r12 r20 r21 r22 +
  wQ T a0 * ((r00 : ℤ) ^ 2 + (r01 : ℤ) ^ 2 + (r02 : ℤ) ^ 2) + wC T a0 * phi3 r00 r01 r02 +
  wQ T a1 * ((r10 : ℤ) ^ 2 + (r11 : ℤ) ^ 2 + (r12 : ℤ) ^ 2) + wC T a1 * phi3 r10 r11 r12 +
  wQ T a2 * ((r20 : ℤ) ^ 2 + (r21 : ℤ) ^ 2 + (r22 : ℤ) ^ 2) + wC T a2 * phi3 r20 r21 r22

/-- Full 4-pencil codimension-2 dual evaluation on a `3 × 3` grid `(c00..c22)`. -/
def gridDualVal (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) : ℤ :=
  pencilDualVal wCnt wPC wQ wC c00 c01 c02 c10 c11 c12 c20 c21 c22 +
  pencilDualVal wCnt wPC wQ wC c00 c10 c20 c01 c11 c21 c02 c12 c22 +
  pencilDualVal wCnt wPC wQ wC c00 c21 c12 c10 c01 c22 c20 c11 c02 +
  pencilDualVal wCnt wPC wQ wC c00 c11 c22 c10 c21 c02 c20 c01 c12

/-- Coupled hyperplane dual evaluation at `n + 2` (matching `12 * pencilDualVal` sum!). -/
def coupledHyperplaneVal (n : ℕ) (yQ yC : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (a0 a1 a2 : ℕ) : ℤ :=
  let T := sort3 a0 a1 a2
  yQ * ((a0 : ℤ) ^ 2 + (a1 : ℤ) ^ 2 + (a2 : ℤ) ^ 2) +
  yC * phi3 a0 a1 a2 -
  12 * (
    (3 ^ (n + 1) - 1 : ℤ) * wCnt T +
    (3 ^ n - 1 : ℤ) * (a0 : ℤ) * (a1 : ℤ) * (a2 : ℤ) * wPC T +
    wQ T a0 * ((3 ^ n - 1 : ℤ) * (a0 : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (a0 : ℤ)) +
    wC T a0 * (2 * ((3 ^ (n + 1) : ℤ) * (a0 : ℤ) - (a0 : ℤ) ^ 3)) +
    wQ T a1 * ((3 ^ n - 1 : ℤ) * (a1 : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (a1 : ℤ)) +
    wC T a1 * (2 * ((3 ^ (n + 1) : ℤ) * (a1 : ℤ) - (a1 : ℤ) ^ 3)) +
    wQ T a2 * ((3 ^ n - 1 : ℤ) * (a2 : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (a2 : ℤ)) +
    wC T a2 * (2 * ((3 ^ (n + 1) : ℤ) * (a2 : ℤ) - (a2 : ℤ) ^ 3))
  )

/-- Check all 12 affine lines of a `3 × 3` grid against `validLine`. -/
def all12LinesValid (validLine : ℕ → ℕ → ℕ → Bool)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℕ) : Bool :=
  validLine c00 c01 c02 && validLine c10 c11 c12 && validLine c20 c21 c22 &&
  validLine c00 c10 c20 && validLine c01 c11 c21 && validLine c02 c12 c22 &&
  validLine c00 c21 c12 && validLine c10 c01 c22 && validLine c20 c11 c02 &&
  validLine c00 c11 c22 && validLine c10 c21 c02 && validLine c20 c01 c12

/-- Exact sum of `pencilDualVal` over `β ∈ extDuals α` for a fixed `α ≠ 0`. -/
lemma sum_extDuals_pencilDualVal {n : ℕ} {s : Finset (Point (n + 2))} (hs : IsCap s)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ) (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    {α : Point (n + 2)} (hα : α ≠ 0) :
    ∑ β ∈ extDuals α,
      pencilDualVal wCnt wPC wQ wC
        (cell s α β 0 0).card (cell s α β 0 1).card (cell s α β 0 2).card
        (cell s α β 1 0).card (cell s α β 1 1).card (cell s α β 1 2).card
        (cell s α β 2 0).card (cell s α β 2 1).card (cell s α β 2 2).card =
    3 * (
      let a0 := (fiber s α 0).card
      let a1 := (fiber s α 1).card
      let a2 := (fiber s α 2).card
      let T := sort3 a0 a1 a2
      (3 ^ (n + 1) - 1 : ℤ) * wCnt T +
      (3 ^ n - 1 : ℤ) * (a0 : ℤ) * (a1 : ℤ) * (a2 : ℤ) * wPC T +
      wQ T a0 * ((3 ^ n - 1 : ℤ) * (a0 : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (a0 : ℤ)) +
      wC T a0 * (2 * ((3 ^ (n + 1) : ℤ) * (a0 : ℤ) - (a0 : ℤ) ^ 3)) +
      wQ T a1 * ((3 ^ n - 1 : ℤ) * (a1 : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (a1 : ℤ)) +
      wC T a1 * (2 * ((3 ^ (n + 1) : ℤ) * (a1 : ℤ) - (a1 : ℤ) ^ 3)) +
      wQ T a2 * ((3 ^ n - 1 : ℤ) * (a2 : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (a2 : ℤ)) +
      wC T a2 * (2 * ((3 ^ (n + 1) : ℤ) * (a2 : ℤ) - (a2 : ℤ) ^ 3))
    ) := by
  let a0 := (fiber s α 0).card
  let a1 := (fiber s α 1).card
  let a2 := (fiber s α 2).card
  let T := sort3 a0 a1 a2
  have hrewrite : ∀ β ∈ extDuals α,
      pencilDualVal wCnt wPC wQ wC
        (cell s α β 0 0).card (cell s α β 0 1).card (cell s α β 0 2).card
        (cell s α β 1 0).card (cell s α β 1 1).card (cell s α β 1 2).card
        (cell s α β 2 0).card (cell s α β 2 1).card (cell s α β 2 2).card =
      wCnt T +
      wPC T * crossCubic3x3
        (cellZ s α β 0 0) (cellZ s α β 0 1) (cellZ s α β 0 2)
        (cellZ s α β 1 0) (cellZ s α β 1 1) (cellZ s α β 1 2)
        (cellZ s α β 2 0) (cellZ s α β 2 1) (cellZ s α β 2 2) +
      wQ T a0 * (cellZ s α β 0 0 ^ 2 + cellZ s α β 0 1 ^ 2 + cellZ s α β 0 2 ^ 2) +
      wC T a0 * phi3 (cellZ s α β 0 0) (cellZ s α β 0 1) (cellZ s α β 0 2) +
      wQ T a1 * (cellZ s α β 1 0 ^ 2 + cellZ s α β 1 1 ^ 2 + cellZ s α β 1 2 ^ 2) +
      wC T a1 * phi3 (cellZ s α β 1 0) (cellZ s α β 1 1) (cellZ s α β 1 2) +
      wQ T a2 * (cellZ s α β 2 0 ^ 2 + cellZ s α β 2 1 ^ 2 + cellZ s α β 2 2 ^ 2) +
      wC T a2 * phi3 (cellZ s α β 2 0) (cellZ s α β 2 1) (cellZ s α β 2 2) := by
    intro β _
    unfold pencilDualVal
    rw [cell_row_sum s α β 0, cell_row_sum s α β 1, cell_row_sum s α β 2]
    rfl
  rw [sum_congr rfl hrewrite]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_add_distrib, sum_add_distrib, sum_add_distrib]
  simp only [sum_const, nsmul_eq_mul, ← mul_sum]
  rw [cast_card_extDuals n hα, cross_cubic_sum hs hα,
    row_quadratic_sum s hα 0, row_cubic_sum hs hα 0,
    row_quadratic_sum s hα 1, row_cubic_sum hs hα 1,
    row_quadratic_sum s hα 2, row_cubic_sum hs hα 2]
  unfold fiberZ a0 a1 a2 T
  ring

/-- **General Codimension-2 12-Line Flag Farkas Bounding Theorem (`∀ n`)**:
Suppose `UpperBound n R₂` and `UpperBound (n + 1) R₁` hold, `validLine` holds on all
`(n+1)`-cap hyperplane triples, and integer dual weights `(yQ, yC, wCnt, wPC, wQ, wC, muX, muZ)`
satisfy:
1. `coupledHyperplaneVal ≥ muX` on all compositions `a₀ + a₁ + a₂ = M` (`validLine` or `≤ R₁`),
2. `gridDualVal ≥ muZ` on all `3 × 3` grids summing to `M` whose 12 lines satisfy `validLine`
   and whose 4 pencil sums are `≤ R₁`, and
3. Strict global violation against the exact quadratic + cubic RHS.
Then `UpperBound (n + 2) (M - 1)` holds unconditionally! -/
theorem codim2_flag_farkas_upperBound {n R₁ R₂ M : ℕ} (hM : 1 ≤ M)
    (hu₂ : UpperBound n R₂)
    (hu₁ : UpperBound (n + 1) R₁)
    (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧
      validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧
      validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (hsub : ∀ (s' : Finset (Point (n + 1))), IsCap s' →
      ∀ γ' : Point (n + 1), γ' ≠ 0 →
        validLine (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true)
    (yQ yC muX muZ : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ)
    (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (hX : ∀ a0 a1 a2 : Fin (R₁ + 1),
      a0.val + a1.val + a2.val = M →
      muX ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC a0.val a1.val a2.val)
    (hZ : ∀ c00 c01 c02 c10 c11 c12 c20 c21 c22 : Fin (R₂ + 1),
      (c00.val + c01.val + c02.val) + (c10.val + c11.val + c12.val) + (c20.val + c21.val + c22.val) = M →
      all12LinesValid validLine
        c00.val c01.val c02.val c10.val c11.val c12.val c20.val c21.val c22.val = true →
      muZ ≤ gridDualVal wCnt wPC wQ wC
        c00.val c01.val c02.val c10.val c11.val c12.val c20.val c21.val c22.val)
    (hstrict :
      yQ * ((3 ^ (n + 1) - 1 : ℤ) * (M : ℤ) ^ 2 + 2 * (3 ^ (n + 1) : ℤ) * (M : ℤ)) +
      yC * (2 * ((3 ^ (n + 2) : ℤ) * (M : ℤ) - (M : ℤ) ^ 3)) <
      (3 ^ (n + 2) - 1 : ℤ) * muX +
      (3 ^ (n + 2) - 1 : ℤ) * (3 ^ (n + 2) - 3 : ℤ) * muZ) :
    UpperBound (n + 2) (M - 1) := by
  intro s0 hs0
  by_contra! hgt
  obtain ⟨s, hsub_s, hcard⟩ := exists_subset_card_eq (show M ≤ s0.card by omega)
  have hs : IsCap s := fun x hx y hy z hz => hs0 x (hsub_s hx) y (hsub_s hy) z (hsub_s hz)
  let D₁ := univ.erase (0 : Point (n + 2))
  let D₂ := indepPairs (n + 2)

  -- 1. Every cell in `(α, β) ∈ D₂` has size `≤ R₂` via `row_inherits_subcap_predicate`!
  have hcell_le {α β : Point (n + 2)} (hind : IsIndepPair α β) (i j : ZMod 3) :
      (cell s α β i j).card ≤ R₂ := by
    let bnd (a b c : ℕ) : Bool := decide (a ≤ R₂ ∧ b ≤ R₂ ∧ c ≤ R₂)
    have hsym_b : ∀ a b c : ℕ,
        bnd a b c = bnd a c b ∧ bnd a b c = bnd b a c ∧ bnd a b c = bnd b c a ∧
        bnd a b c = bnd c a b ∧ bnd a b c = bnd c b a := by
      intro a b c; simp only [bnd, decide_eq_decide]; tauto
    have hsub_b : ∀ (s' : Finset (Point (n + 1))), IsCap s' →
        ∀ γ' : Point (n + 1), γ' ≠ 0 →
          bnd (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true := by
      intro s' hs' γ' hγ'
      simp only [bnd, decide_eq_true_eq]
      exact ⟨fiber_upperBound hu₂ hs' hγ' 0, fiber_upperBound hu₂ hs' hγ' 1, fiber_upperBound hu₂ hs' hγ' 2⟩
    have hrow := row_inherits_subcap_predicate bnd hsym_b hsub_b hs hind i
    simp only [bnd, decide_eq_true_eq] at hrow
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2) j
    rcases hj with rfl | rfl | rfl
    · exact hrow.1
    · exact hrow.2.1
    · exact hrow.2.2

  -- 2. Pointwise `hX` bound summed over `α ∈ D₁`:
  have hsumX : (D₁.card : ℤ) * muX ≤
      ∑ α ∈ D₁, coupledHyperplaneVal n yQ yC wCnt wPC wQ wC
        (fiber s α 0).card (fiber s α 1).card (fiber s α 2).card := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun α hα => ?_
    have hα0 := (mem_erase.mp hα).1
    let f0 : Fin (R₁ + 1) := ⟨(fiber s α 0).card, Nat.lt_succ_of_le (fiber_upperBound hu₁ hs hα0 0)⟩
    let f1 : Fin (R₁ + 1) := ⟨(fiber s α 1).card, Nat.lt_succ_of_le (fiber_upperBound hu₁ hs hα0 1)⟩
    let f2 : Fin (R₁ + 1) := ⟨(fiber s α 2).card, Nat.lt_succ_of_le (fiber_upperBound hu₁ hs hα0 2)⟩
    exact hX f0 f1 f2 ((fiber_card_sum s α).trans hcard)

  -- 3. Pointwise `hZ` bound summed over `p = (α, β) ∈ D₂`:
  have hsumZ : (D₂.card : ℤ) * muZ ≤
      ∑ p ∈ D₂, gridDualVal wCnt wPC wQ wC
        (cell s p.1 p.2 0 0).card (cell s p.1 p.2 0 1).card (cell s p.1 p.2 0 2).card
        (cell s p.1 p.2 1 0).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 1 2).card
        (cell s p.1 p.2 2 0).card (cell s p.1 p.2 2 1).card (cell s p.1 p.2 2 2).card := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun ⟨α, β⟩ hp => ?_
    have hind : IsIndepPair α β := (mem_filter.mp hp).2
    let mkC (i j : ZMod 3) : Fin (R₂ + 1) := ⟨(cell s α β i j).card, Nat.lt_succ_of_le (hcell_le hind i j)⟩
    have h12 : all12LinesValid validLine
        (cell s α β 0 0).card (cell s α β 0 1).card (cell s α β 0 2).card
        (cell s α β 1 0).card (cell s α β 1 1).card (cell s α β 1 2).card
        (cell s α β 2 0).card (cell s α β 2 1).card (cell s α β 2 2).card = true := by
      unfold all12LinesValid
      have r0 := row_inherits_subcap_predicate validLine hsym hsub hs hind 0
      have r1 := row_inherits_subcap_predicate validLine hsym hsub hs hind 1
      have r2 := row_inherits_subcap_predicate validLine hsym hsub hs hind 2
      have c0 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_swap hind) 0
      have c1 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_swap hind) 1
      have c2 := row_inherits_subcap_predicate validLine hsym hsub hs (isIndepPair_swap hind) 2
      simp only [cell_swap] at c0 c1 c2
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
      simp [r0, r1, r2, c0, c1, c2, d0, d1, d2, g0, g1, g2]
    exact hZ (mkC 0 0) (mkC 0 1) (mkC 0 2) (mkC 1 0) (mkC 1 1) (mkC 1 2) (mkC 2 0) (mkC 2 1) (mkC 2 2)
      ((cell_grid_sum s α β).trans hcard) h12

  -- 4. All 4 pencils of `gridDualVal` sum over `D₂` to `4 * ∑ p ∈ D₂, pencilDualVal(p)`:
  let P0 (α β : Point (n + 2)) : ℤ :=
    pencilDualVal wCnt wPC wQ wC
      (cell s α β 0 0).card (cell s α β 0 1).card (cell s α β 0 2).card
      (cell s α β 1 0).card (cell s α β 1 1).card (cell s α β 1 2).card
      (cell s α β 2 0).card (cell s α β 2 1).card (cell s α β 2 2).card
  have hp1_eq : ∀ p ∈ D₂,
      pencilDualVal wCnt wPC wQ wC
        (cell s p.1 p.2 0 0).card (cell s p.1 p.2 1 0).card (cell s p.1 p.2 2 0).card
        (cell s p.1 p.2 0 1).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 2 1).card
        (cell s p.1 p.2 0 2).card (cell s p.1 p.2 1 2).card (cell s p.1 p.2 2 2).card =
      P0 p.2 p.1 := by
    intro ⟨α, β⟩ _; dsimp [P0]; simp only [cell_swap]
  have hp2_eq : ∀ p ∈ D₂,
      pencilDualVal wCnt wPC wQ wC
        (cell s p.1 p.2 0 0).card (cell s p.1 p.2 2 1).card (cell s p.1 p.2 1 2).card
        (cell s p.1 p.2 1 0).card (cell s p.1 p.2 0 1).card (cell s p.1 p.2 2 2).card
        (cell s p.1 p.2 2 0).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 0 2).card =
      P0 (p.1 + p.2) p.2 := by
    intro ⟨α, β⟩ _; dsimp [P0]
    simp only [cell_shear,
      show (0 : ZMod 3) - 0 = 0 by decide, show (0 : ZMod 3) - 1 = 2 by decide, show (0 : ZMod 3) - 2 = 1 by decide,
      show (1 : ZMod 3) - 0 = 1 by decide, show (1 : ZMod 3) - 1 = 0 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
      show (2 : ZMod 3) - 0 = 2 by decide, show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) - 2 = 0 by decide]
  have hp3_eq : ∀ p ∈ D₂,
      pencilDualVal wCnt wPC wQ wC
        (cell s p.1 p.2 0 0).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 2 2).card
        (cell s p.1 p.2 1 0).card (cell s p.1 p.2 2 1).card (cell s p.1 p.2 0 2).card
        (cell s p.1 p.2 2 0).card (cell s p.1 p.2 0 1).card (cell s p.1 p.2 1 2).card =
      P0 (p.1 + (p.2 + p.2)) p.2 := by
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
    unfold gridDualVal
    simp only [sum_add_distrib]
    rw [sum_congr rfl hp1_eq, sum_congr rfl hp2_eq, sum_congr rfl hp3_eq]
    dsimp [D₂]
    rw [sum_indepPairs_swap P0, sum_indepPairs_shear P0, sum_indepPairs_shear2 P0]
    rw [sum_indepPairs P0]
    dsimp [D₁]
    ring

  -- 5. Cancel the coupled sum identically against `coupledHyperplaneVal`!
  have hcancel :
      (∑ α ∈ D₁, coupledHyperplaneVal n yQ yC wCnt wPC wQ wC
        (fiber s α 0).card (fiber s α 1).card (fiber s α 2).card) +
      (4 * ∑ α ∈ D₁, ∑ β ∈ extDuals α, P0 α β) =
      yQ * ((3 ^ (n + 1) - 1 : ℤ) * (M : ℤ) ^ 2 + 2 * (3 ^ (n + 1) : ℤ) * (M : ℤ)) +
      yC * (2 * ((3 ^ (n + 2) : ℤ) * (M : ℤ) - (M : ℤ) ^ 3)) := by
    rw [mul_sum, ← sum_add_distrib]
    have hterm : ∀ α ∈ D₁,
        coupledHyperplaneVal n yQ yC wCnt wPC wQ wC
          (fiber s α 0).card (fiber s α 1).card (fiber s α 2).card +
        4 * ∑ β ∈ extDuals α, P0 α β =
        yQ * (fiberZ s α 0 ^ 2 + fiberZ s α 1 ^ 2 + fiberZ s α 2 ^ 2) +
        yC * phi3 (fiberZ s α 0) (fiberZ s α 1) (fiberZ s α 2) := by
      intro α hα
      dsimp [P0]
      rw [sum_extDuals_pencilDualVal hs wCnt wPC wQ wC (mem_erase.mp hα).1]
      unfold coupledHyperplaneVal fiberZ
      ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum]
    dsimp [D₁]
    rw [hyperplane_quadratic_sum s, hyperplane_cubic_sum hs, hcard]

  have hcomb := add_le_add hsumX hsumZ
  rw [hZ_total, hcancel] at hcomb
  dsimp [D₁, D₂] at hcomb
  rw [cast_card_nonZeroDuals (n + 1), cast_card_indepPairs n] at hcomb
  change ((3 ^ (n + 2) - 1 : ℤ) * muX + (3 ^ (n + 2) - 1 : ℤ) * (3 ^ (n + 2) - 3 : ℤ) * muZ ≤ _) at hcomb
  omega

/-- Fast Row-Bucketed Corollary of `codim2_flag_farkas_upperBound` for instant pure-kernel `decide`. -/
theorem codim2_flag_farkas_bucketed {n R₁ R₂ M : ℕ} (hM : 1 ≤ M)
    (hu₂ : UpperBound n R₂)
    (hu₁ : UpperBound (n + 1) R₁)
    (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧
      validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧
      validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (hsub : ∀ (s' : Finset (Point (n + 1))), IsCap s' →
      ∀ γ' : Point (n + 1), γ' ≠ 0 →
        validLine (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true)
    (pencils : List (ℕ × ℕ × ℕ))
    (rowsBySum : ℕ → List (ℕ × ℕ × ℕ))
    (hLineSum : ∀ c0 c1 c2 : Fin (R₂ + 1),
      validLine c0.val c1.val c2.val = true → c0.val + c1.val + c2.val ≤ R₁)
    (hPencils : ∀ a0 a1 a2 : Fin (R₁ + 1),
      a0.val + a1.val + a2.val = M → (a0.val, a1.val, a2.val) ∈ pencils)
    (hRows : ∀ c0 c1 c2 : Fin (R₂ + 1),
      validLine c0.val c1.val c2.val = true →
      (c0.val, c1.val, c2.val) ∈ rowsBySum (c0.val + c1.val + c2.val))
    (yQ yC muX muZ : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ)
    (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (hX_list : (pencils.all fun t =>
      decide (muX ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC t.1 t.2.1 t.2.2)) = true)
    (hZ_list : (pencils.all fun p =>
      (rowsBySum p.1).all fun r0 =>
        (rowsBySum p.2.1).all fun r1 =>
          (rowsBySum p.2.2).all fun r2 =>
            if all12LinesValid validLine r0.1 r0.2.1 r0.2.2 r1.1 r1.2.1 r1.2.2 r2.1 r2.2.1 r2.2.2 then
              decide (muZ ≤ gridDualVal wCnt wPC wQ wC r0.1 r0.2.1 r0.2.2 r1.1 r1.2.1 r1.2.2 r2.1 r2.2.1 r2.2.2)
            else true) = true)
    (hstrict :
      yQ * ((3 ^ (n + 1) - 1 : ℤ) * (M : ℤ) ^ 2 + 2 * (3 ^ (n + 1) : ℤ) * (M : ℤ)) +
      yC * (2 * ((3 ^ (n + 2) : ℤ) * (M : ℤ) - (M : ℤ) ^ 3)) <
      (3 ^ (n + 2) - 1 : ℤ) * muX +
      (3 ^ (n + 2) - 1 : ℤ) * (3 ^ (n + 2) - 3 : ℤ) * muZ) :
    UpperBound (n + 2) (M - 1) := by
  refine codim2_flag_farkas_upperBound hM hu₂ hu₁ validLine hsym hsub yQ yC muX muZ wCnt wPC wQ wC ?_ ?_ hstrict
  · intro a0 a1 a2 hsum
    have hm := hPencils a0 a1 a2 hsum
    exact of_decide_eq_true ((List.all_eq_true.mp hX_list) (a0.val, a1.val, a2.val) hm)
  · intro c00 c01 c02 c10 c11 c12 c20 c21 c22 hsum h12
    have h12' := h12
    unfold all12LinesValid at h12'
    simp only [Bool.and_eq_true] at h12'
    have vl0 : validLine c00.val c01.val c02.val = true := h12'.1.1.1.1.1.1.1.1.1.1.1
    have vl1 : validLine c10.val c11.val c12.val = true := h12'.1.1.1.1.1.1.1.1.1.1.2
    have vl2 : validLine c20.val c21.val c22.val = true := h12'.1.1.1.1.1.1.1.1.1.2
    let f0 : Fin (R₁ + 1) := ⟨c00.val + c01.val + c02.val, Nat.lt_succ_of_le (hLineSum c00 c01 c02 vl0)⟩
    let f1 : Fin (R₁ + 1) := ⟨c10.val + c11.val + c12.val, Nat.lt_succ_of_le (hLineSum c10 c11 c12 vl1)⟩
    let f2 : Fin (R₁ + 1) := ⟨c20.val + c21.val + c22.val, Nat.lt_succ_of_le (hLineSum c20 c21 c22 vl2)⟩
    have hp := hPencils f0 f1 f2 hsum
    have hr0 := hRows c00 c01 c02 vl0
    have hr1 := hRows c10 c11 c12 vl1
    have hr2 := hRows c20 c21 c22 vl2
    have s1 := (List.all_eq_true.mp hZ_list) (f0.val, f1.val, f2.val) hp
    have s2 := (List.all_eq_true.mp s1) (c00.val, c01.val, c02.val) hr0
    have s3 := (List.all_eq_true.mp s2) (c10.val, c11.val, c12.val) hr1
    have s4 := (List.all_eq_true.mp s3) (c20.val, c21.val, c22.val) hr2
    dsimp at s4
    simp only [h12, ↓reduceIte] at s4
    exact of_decide_eq_true s4

/-- Negating a functional (`α + α = -α` in `𝔽₃ᵐ`) swaps fibers `1` and `2` and fixes fiber `0`. -/
lemma fiber_double_zero {m : ℕ} (s : Finset (Point m)) (α : Point m) :
    fiber s (α + α) 0 = fiber s α 0 := by
  ext x; simp only [fiber, mem_filter, dot_add_left]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, (by decide : ∀ a : ZMod 3, a + a = 0 → a = 0) (dot α x) h⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, by rw [h]; decide⟩

lemma fiber_double_one {m : ℕ} (s : Finset (Point m)) (α : Point m) :
    fiber s (α + α) 1 = fiber s α 2 := by
  ext x; simp only [fiber, mem_filter, dot_add_left]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, (by decide : ∀ a : ZMod 3, a + a = 1 → a = 2) (dot α x) h⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, by rw [h]; decide⟩

lemma fiber_double_two {m : ℕ} (s : Finset (Point m)) (α : Point m) :
    fiber s (α + α) 2 = fiber s α 1 := by
  ext x; simp only [fiber, mem_filter, dot_add_left]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, (by decide : ∀ a : ZMod 3, a + a = 2 → a = 1) (dot α x) h⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, by rw [h]; decide⟩

/-- **General 2-Step Hyperplane Spectrum Pruning Theorem (`∀ n`)**:
If `γ₀ ≠ 0` realizes a forbidden hyperplane triple `(a₀, a₁, a₂)` in an `(n+2)`-cap `s` of size `M`,
then both `γ₀` and `γ₀ + γ₀ ≠ γ₀` realize `forbidden`, contributing `2 * muForb` while the
remaining `3^(n+2) - 3` nonzero duals contribute `(3^(n+2) - 3) * muX`. Strict violation against
the global RHS certifies `forbidden = false` for all `γ₀ ≠ 0`! -/
theorem codim2_exclude_hyperplane_set {n R₁ R₂ M : ℕ}
    (hu₂ : UpperBound n R₂)
    (hu₁ : UpperBound (n + 1) R₁)
    (validLine : ℕ → ℕ → ℕ → Bool)
    (hsym : ∀ a b c : ℕ,
      validLine a b c = validLine a c b ∧
      validLine a b c = validLine b a c ∧
      validLine a b c = validLine b c a ∧
      validLine a b c = validLine c a b ∧
      validLine a b c = validLine c b a)
    (hsub : ∀ (s' : Finset (Point (n + 1))), IsCap s' →
      ∀ γ' : Point (n + 1), γ' ≠ 0 →
        validLine (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true)
    (forbidden : ℕ → ℕ → ℕ → Bool)
    (hforb_swap : ∀ a b c : ℕ, forbidden a b c = forbidden a c b)
    (pencils : List (ℕ × ℕ × ℕ))
    (rowsBySum : ℕ → List (ℕ × ℕ × ℕ))
    (hLineSum : ∀ c0 c1 c2 : Fin (R₂ + 1),
      validLine c0.val c1.val c2.val = true → c0.val + c1.val + c2.val ≤ R₁)
    (hPencils : ∀ a0 a1 a2 : Fin (R₁ + 1),
      a0.val + a1.val + a2.val = M → (a0.val, a1.val, a2.val) ∈ pencils)
    (hRows : ∀ c0 c1 c2 : Fin (R₂ + 1),
      validLine c0.val c1.val c2.val = true →
      (c0.val, c1.val, c2.val) ∈ rowsBySum (c0.val + c1.val + c2.val))
    (yQ yC muX muForb muZ : ℤ)
    (wCnt wPC : ℕ × ℕ × ℕ → ℤ)
    (wQ wC : ℕ × ℕ × ℕ → ℕ → ℤ)
    (hX_list : (pencils.all fun t =>
      decide (muX ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC t.1 t.2.1 t.2.2 ∧
        (forbidden t.1 t.2.1 t.2.2 = false ∨
         muForb ≤ coupledHyperplaneVal n yQ yC wCnt wPC wQ wC t.1 t.2.1 t.2.2))) = true)
    (hZ_list : (pencils.all fun p =>
      (rowsBySum p.1).all fun r0 =>
        (rowsBySum p.2.1).all fun r1 =>
          (rowsBySum p.2.2).all fun r2 =>
            if all12LinesValid validLine r0.1 r0.2.1 r0.2.2 r1.1 r1.2.1 r1.2.2 r2.1 r2.2.1 r2.2.2 then
              decide (muZ ≤ gridDualVal wCnt wPC wQ wC r0.1 r0.2.1 r0.2.2 r1.1 r1.2.1 r1.2.2 r2.1 r2.2.1 r2.2.2)
            else true) = true)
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
  have hforb0 : forbidden (fiber s γ₀ 0).card (fiber s γ₀ 1).card (fiber s γ₀ 2).card = true :=
    Bool.eq_true_of_not_eq_false hnot
  let D₁ := univ.erase (0 : Point (n + 2))
  let D₂ := indepPairs (n + 2)
  let V (α : Point (n + 2)) : ℤ :=
    coupledHyperplaneVal n yQ yC wCnt wPC wQ wC (fiber s α 0).card (fiber s α 1).card (fiber s α 2).card

  have hV_all : ∀ α ∈ D₁, muX ≤ V α ∧
      (forbidden (fiber s α 0).card (fiber s α 1).card (fiber s α 2).card = false ∨ muForb ≤ V α) := by
    intro α hα
    have hα0 := (mem_erase.mp hα).1
    let f0 : Fin (R₁ + 1) := ⟨(fiber s α 0).card, Nat.lt_succ_of_le (fiber_upperBound hu₁ hs hα0 0)⟩
    let f1 : Fin (R₁ + 1) := ⟨(fiber s α 1).card, Nat.lt_succ_of_le (fiber_upperBound hu₁ hs hα0 1)⟩
    let f2 : Fin (R₁ + 1) := ⟨(fiber s α 2).card, Nat.lt_succ_of_le (fiber_upperBound hu₁ hs hα0 2)⟩
    have hm := hPencils f0 f1 f2 ((fiber_card_sum s α).trans hcard)
    exact of_decide_eq_true ((List.all_eq_true.mp hX_list) (f0.val, f1.val, f2.val) hm)

  have hγ₀_mem : γ₀ ∈ D₁ := mem_erase.mpr ⟨hγ₀, mem_univ _⟩
  have h2γ_mem : γ₀ + γ₀ ∈ D₁.erase γ₀ :=
    mem_erase.mpr ⟨point_double_ne_self hγ₀, mem_erase.mpr ⟨point_double_ne_zero hγ₀, mem_univ _⟩⟩
  have hforb2 : forbidden (fiber s (γ₀ + γ₀) 0).card (fiber s (γ₀ + γ₀) 1).card (fiber s (γ₀ + γ₀) 2).card = true := by
    rw [fiber_double_zero, fiber_double_one, fiber_double_two, ← hforb_swap]
    exact hforb0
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
    have s1 := add_sum_erase D₁ V hγ₀_mem
    have s2 := add_sum_erase (D₁.erase γ₀) V h2γ_mem
    dsimp [R_set]; omega
  have hR_card : (R_set.card : ℤ) = 3 ^ (n + 2) - 3 := by
    dsimp [R_set, D₁]
    exact (cast_card_extDuals n hγ₀).trans (by ring)
  have hR_ge : (3 ^ (n + 2) - 3 : ℤ) * muX ≤ ∑ α ∈ R_set, V α := by
    rw [← hR_card, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun α hα => (hV_all α (mem_erase.mp (mem_erase.mp hα).2).2).1
  have hsumX : 2 * muForb + (3 ^ (n + 2) - 3 : ℤ) * muX ≤ ∑ α ∈ D₁, V α := by
    rw [hsum_split]; omega

  have hcell_le {α β : Point (n + 2)} (hind : IsIndepPair α β) (i j : ZMod 3) :
      (cell s α β i j).card ≤ R₂ := by
    let bnd (a b c : ℕ) : Bool := decide (a ≤ R₂ ∧ b ≤ R₂ ∧ c ≤ R₂)
    have hsym_b : ∀ a b c : ℕ,
        bnd a b c = bnd a c b ∧ bnd a b c = bnd b a c ∧ bnd a b c = bnd b c a ∧
        bnd a b c = bnd c a b ∧ bnd a b c = bnd c b a := by
      intro a b c; simp only [bnd, decide_eq_decide]; tauto
    have hsub_b : ∀ (s' : Finset (Point (n + 1))), IsCap s' →
        ∀ γ' : Point (n + 1), γ' ≠ 0 →
          bnd (fiber s' γ' 0).card (fiber s' γ' 1).card (fiber s' γ' 2).card = true := by
      intro s' hs' γ' hγ'
      simp only [bnd, decide_eq_true_eq]
      exact ⟨fiber_upperBound hu₂ hs' hγ' 0, fiber_upperBound hu₂ hs' hγ' 1, fiber_upperBound hu₂ hs' hγ' 2⟩
    have hrow := row_inherits_subcap_predicate bnd hsym_b hsub_b hs hind i
    simp only [bnd, decide_eq_true_eq] at hrow
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2) j
    rcases hj with rfl | rfl | rfl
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
    let c00 : Fin (R₂ + 1) := ⟨(cell s α β 0 0).card, Nat.lt_succ_of_le (hcell_le hind 0 0)⟩
    let c01 : Fin (R₂ + 1) := ⟨(cell s α β 0 1).card, Nat.lt_succ_of_le (hcell_le hind 0 1)⟩
    let c02 : Fin (R₂ + 1) := ⟨(cell s α β 0 2).card, Nat.lt_succ_of_le (hcell_le hind 0 2)⟩
    let c10 : Fin (R₂ + 1) := ⟨(cell s α β 1 0).card, Nat.lt_succ_of_le (hcell_le hind 1 0)⟩
    let c11 : Fin (R₂ + 1) := ⟨(cell s α β 1 1).card, Nat.lt_succ_of_le (hcell_le hind 1 1)⟩
    let c12 : Fin (R₂ + 1) := ⟨(cell s α β 1 2).card, Nat.lt_succ_of_le (hcell_le hind 1 2)⟩
    let c20 : Fin (R₂ + 1) := ⟨(cell s α β 2 0).card, Nat.lt_succ_of_le (hcell_le hind 2 0)⟩
    let c21 : Fin (R₂ + 1) := ⟨(cell s α β 2 1).card, Nat.lt_succ_of_le (hcell_le hind 2 1)⟩
    let c22 : Fin (R₂ + 1) := ⟨(cell s α β 2 2).card, Nat.lt_succ_of_le (hcell_le hind 2 2)⟩
    have h12 : all12LinesValid validLine
        c00.val c01.val c02.val c10.val c11.val c12.val c20.val c21.val c22.val = true := by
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
      simp [c00, c01, c02, c10, c11, c12, c20, c21, c22, r0, r1, r2, k0, k1, k2, d0, d1, d2, g0, g1, g2]
    have h12' := h12; unfold all12LinesValid at h12'; simp only [Bool.and_eq_true] at h12'
    have vl0 : validLine c00.val c01.val c02.val = true := h12'.1.1.1.1.1.1.1.1.1.1.1
    have vl1 : validLine c10.val c11.val c12.val = true := h12'.1.1.1.1.1.1.1.1.1.1.2
    have vl2 : validLine c20.val c21.val c22.val = true := h12'.1.1.1.1.1.1.1.1.1.2
    let f0 : Fin (R₁ + 1) := ⟨c00.val + c01.val + c02.val, Nat.lt_succ_of_le (hLineSum c00 c01 c02 vl0)⟩
    let f1 : Fin (R₁ + 1) := ⟨c10.val + c11.val + c12.val, Nat.lt_succ_of_le (hLineSum c10 c11 c12 vl1)⟩
    let f2 : Fin (R₁ + 1) := ⟨c20.val + c21.val + c22.val, Nat.lt_succ_of_le (hLineSum c20 c21 c22 vl2)⟩
    have s1 := (List.all_eq_true.mp hZ_list) (f0.val, f1.val, f2.val) (hPencils f0 f1 f2 ((cell_grid_sum s α β).trans hcard))
    have s2 := (List.all_eq_true.mp s1) (c00.val, c01.val, c02.val) (hRows c00 c01 c02 vl0)
    have s3 := (List.all_eq_true.mp s2) (c10.val, c11.val, c12.val) (hRows c10 c11 c12 vl1)
    have s4 := (List.all_eq_true.mp s3) (c20.val, c21.val, c22.val) (hRows c20 c21 c22 vl2)
    dsimp at s4; simp only [h12, ↓reduceIte] at s4; exact of_decide_eq_true s4

  let P0 (α β : Point (n + 2)) : ℤ :=
    pencilDualVal wCnt wPC wQ wC
      (cell s α β 0 0).card (cell s α β 0 1).card (cell s α β 0 2).card
      (cell s α β 1 0).card (cell s α β 1 1).card (cell s α β 1 2).card
      (cell s α β 2 0).card (cell s α β 2 1).card (cell s α β 2 2).card
  have hp1_eq : ∀ p ∈ D₂,
      pencilDualVal wCnt wPC wQ wC
        (cell s p.1 p.2 0 0).card (cell s p.1 p.2 1 0).card (cell s p.1 p.2 2 0).card
        (cell s p.1 p.2 0 1).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 2 1).card
        (cell s p.1 p.2 0 2).card (cell s p.1 p.2 1 2).card (cell s p.1 p.2 2 2).card = P0 p.2 p.1 := by
    intro ⟨α, β⟩ _; dsimp [P0]; simp only [cell_swap]
  have hp2_eq : ∀ p ∈ D₂,
      pencilDualVal wCnt wPC wQ wC
        (cell s p.1 p.2 0 0).card (cell s p.1 p.2 2 1).card (cell s p.1 p.2 1 2).card
        (cell s p.1 p.2 1 0).card (cell s p.1 p.2 0 1).card (cell s p.1 p.2 2 2).card
        (cell s p.1 p.2 2 0).card (cell s p.1 p.2 1 1).card (cell s p.1 p.2 0 2).card = P0 (p.1 + p.2) p.2 := by
    intro ⟨α, β⟩ _; dsimp [P0]
    simp only [cell_shear,
      show (0 : ZMod 3) - 0 = 0 by decide, show (0 : ZMod 3) - 1 = 2 by decide, show (0 : ZMod 3) - 2 = 1 by decide,
      show (1 : ZMod 3) - 0 = 1 by decide, show (1 : ZMod 3) - 1 = 0 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
      show (2 : ZMod 3) - 0 = 2 by decide, show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) - 2 = 0 by decide]
  have hp3_eq : ∀ p ∈ D₂,
      pencilDualVal wCnt wPC wQ wC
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

end CapSetFlag
