module

public import CapSetFlag.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.FinCases

/-!
# General Hyperplane Quadratic & Cubic Double-Counting Identities over `𝔽₃ⁿ`

For any dimension `n ≥ 0` and any cap set `s ⊆ 𝔽₃^(n+1)` of size `M = s.card`:
1. **Hyperplane Slice Inheritance (`fiber_upperBound`)**:
   Every affine hyperplane `{x : dot α x = t}` (`α ≠ 0`, `t ∈ ZMod 3`) intersects `s` in
   at most `R` points whenever `UpperBound n R` holds.
2. **Orthogonal Dual Count (`card_orthog_nonZeroDuals`)**:
   Every nonzero vector `v ≠ 0` in `𝔽₃^(n+1)` is orthogonal to exactly `3^n - 1` nonzero
   linear functionals `α ∈ univ.erase 0`.
3. **General Quadratic Identity (`hyperplane_quadratic_sum`)**:
   `∑ α ∈ univ.erase 0, ((fiber 0)² + (fiber 1)² + (fiber 2)²) = (3^n - 1) M² + 2 · 3^n M`.
4. **General Cubic 3-AP Identity (`hyperplane_cubic_sum`)**:
   `∑ α ∈ univ.erase 0, ϕ₃(fiber 0, fiber 1, fiber 2) = 2 · (3^(n+1) M - M³)`.
-/

@[expose] public section

namespace CapSetFlag

open Finset

/-- Standard dot product on `Point m = Fin m → ZMod 3`. -/
def dot {m : ℕ} (α x : Point m) : ZMod 3 :=
  ∑ i : Fin m, α i * x i

/-- Fiber of `s ⊆ 𝔽₃ᵐ` at level `t : ZMod 3` of functional `α`. -/
def fiber {m : ℕ} (s : Finset (Point m)) (α : Point m) (t : ZMod 3) : Finset (Point m) :=
  s.filter (fun x => dot α x = t)

/-- Integer cardinality of `fiber s α t`. -/
def fiberZ {m : ℕ} (s : Finset (Point m)) (α : Point m) (t : ZMod 3) : ℤ :=
  (fiber s α t).card

lemma dot_add_right {m : ℕ} (α x y : Point m) :
    dot α (x + y) = dot α x + dot α y := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

lemma dot_sub_right {m : ℕ} (α x y : Point m) :
    dot α (x - y) = dot α x - dot α y := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma dot_zero_left {m : ℕ} (x : Point m) : dot 0 x = 0 := by
  simp [dot]

lemma dot_zero_right {m : ℕ} (α : Point m) : dot α 0 = 0 := by
  simp [dot]

lemma zmod3_mul_self_eq_one : ∀ c : ZMod 3, c ≠ 0 → c * c = 1 := by
  decide

lemma zmod3_univ_eq : (univ : Finset (ZMod 3)) = {0, 1, 2} := by
  decide

lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ t : ZMod 3, f t = f 0 + f 1 + f 2 := by
  rw [zmod3_univ_eq]
  simp [show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
    show (1 : ZMod 3) ≠ 2 by decide, add_assoc]

lemma exists_coord_ne_zero {m : ℕ} {v : Point m} (hv : v ≠ 0) :
    ∃ k : Fin m, v k ≠ 0 := by
  by_contra! h
  apply hv
  funext i
  exact h i

/-- Partition of a cap `s` into the three affine hyperplanes `{dot α · = 0, 1, 2}`. -/
theorem fiber_card_sum {m : ℕ} (s : Finset (Point m)) (α : Point m) :
    (fiber s α 0).card + (fiber s α 1).card + (fiber s α 2).card = s.card := by
  have h := sum_card_fiberwise_eq_card_filter s (univ : Finset (ZMod 3)) (fun x => dot α x)
  rw [sum_zmod3] at h
  simpa [fiber] using h

theorem fiberZ_sum {m : ℕ} (s : Finset (Point m)) (α : Point m) :
    fiberZ s α 0 + fiberZ s α 1 + fiberZ s α 2 = (s.card : ℤ) := by
  unfold fiberZ
  exact_mod_cast fiber_card_sum s α

/-- Two points agreeing outside coordinate `k` and having the same dot product with `α`
(`α k ≠ 0`) are equal. -/
lemma point_eq_of_removeNth_of_dot {n : ℕ} {α x y : Point (n + 1)} {k : Fin (n + 1)}
    (hk : α k ≠ 0)
    (hrem : k.removeNth x = k.removeNth y)
    (hdot : dot α x = dot α y) : x = y := by
  have hsum_eq : ∑ j : Fin n, α (k.succAbove j) * x (k.succAbove j) =
      ∑ j : Fin n, α (k.succAbove j) * y (k.succAbove j) := by
    refine sum_congr rfl fun j _ => ?_
    have hj : x (k.succAbove j) = y (k.succAbove j) := congrFun hrem j
    rw [hj]
  have hd : α k * x k = α k * y k := by
    unfold dot at hdot
    rw [Fin.sum_univ_succAbove _ k, Fin.sum_univ_succAbove _ k, hsum_eq] at hdot
    exact add_right_cancel hdot
  have hxk : x k = y k := by
    calc x k = (α k * α k) * x k := by rw [zmod3_mul_self_eq_one (α k) hk, one_mul]
      _ = α k * (α k * x k) := by ring
      _ = α k * (α k * y k) := by rw [hd]
      _ = (α k * α k) * y k := by ring
      _ = y k := by rw [zmod3_mul_self_eq_one (α k) hk, one_mul]
  have hins : k.insertNth (x k) (k.removeNth x) = k.insertNth (y k) (k.removeNth y) := by
    rw [hxk, hrem]
  simpa [Fin.insertNth_self_removeNth] using hins

/-- Hyperplane Slice Inheritance Theorem (`∀ n`):
if `UpperBound n R` holds, then every affine hyperplane slice of a cap in `𝔽₃^(n+1)`
has cardinality at most `R`. -/
theorem fiber_upperBound {n R : ℕ} (hu : UpperBound n R)
    {s : Finset (Point (n + 1))} (hs : IsCap s)
    {α : Point (n + 1)} (hα : α ≠ 0) (t : ZMod 3) :
    (fiber s α t).card ≤ R := by
  obtain ⟨k, hk⟩ := exists_coord_ne_zero hα
  let u := fiber s α t
  let proj : Point (n + 1) → Point n := k.removeNth
  have hinj : Set.InjOn proj u := by
    intro x hx y hy hxy
    have hx' := mem_filter.mp (show x ∈ u from hx)
    have hy' := mem_filter.mp (show y ∈ u from hy)
    exact point_eq_of_removeNth_of_dot hk hxy (hx'.2.trans hy'.2.symm)
  have hcap : IsCap (u.image proj) := by
    intro a ha b hb c hc hab hac hbc hsum
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
    have hxy : x ≠ y := fun e => hab (congrArg proj e)
    have hxz : x ≠ z := fun e => hac (congrArg proj e)
    have hyz : y ≠ z := fun e => hbc (congrArg proj e)
    have hx' := mem_filter.mp hx
    have hy' := mem_filter.mp hy
    have hz' := mem_filter.mp hz
    apply hs x hx'.1 y hy'.1 z hz'.1 hxy hxz hyz
    have hrem0 : k.removeNth (x + y + z) = k.removeNth (0 : Point (n + 1)) := by
      funext j
      simpa [proj, Fin.removeNth] using congrFun hsum j
    have hdot0 : dot α (x + y + z) = dot α 0 := by
      rw [dot_add_right, dot_add_right, hx'.2, hy'.2, hz'.2, dot_zero_right]
      exact zmod3_add_self_three t
    exact point_eq_of_removeNth_of_dot hk hrem0 hdot0
  have hcard : u.card = (u.image proj).card := (card_image_of_injOn hinj).symm
  rw [hcard]
  exact hu (u.image proj) hcap

/-- Exact count of linear functionals orthogonal to a nonzero vector `v ∈ 𝔽₃^(n+1)`:
`#{α ∈ 𝔽₃^(n+1) : dot α v = 0} = 3^n`. -/
theorem card_orthog_duals {n : ℕ} {v : Point (n + 1)} (hv : v ≠ 0) :
    (univ.filter (fun α : Point (n + 1) => dot α v = 0)).card = 3 ^ n := by
  obtain ⟨k, hk⟩ := exists_coord_ne_zero hv
  let lift (β : Point n) : Point (n + 1) :=
    k.insertNth (- v k * ∑ j : Fin n, β j * v (k.succAbove j)) β
  have h_eq : univ.filter (fun α : Point (n + 1) => dot α v = 0) =
      (univ : Finset (Point n)).image lift := by
    ext α
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h0
      refine ⟨k.removeNth α, ?_⟩
      unfold dot at h0
      rw [Fin.sum_univ_succAbove _ k] at h0
      have hαk : α k = - v k * ∑ j : Fin n, α (k.succAbove j) * v (k.succAbove j) := by
        have hmul : (α k * v k + ∑ j : Fin n, α (k.succAbove j) * v (k.succAbove j)) * v k = 0 := by
          rw [h0, zero_mul]
        have hvv : v k * v k = 1 := zmod3_mul_self_eq_one (v k) hk
        calc α k = α k * (v k * v k) := by rw [hvv, mul_one]
          _ = (α k * v k + ∑ j : Fin n, α (k.succAbove j) * v (k.succAbove j)) * v k -
              v k * ∑ j : Fin n, α (k.succAbove j) * v (k.succAbove j) := by ring
          _ = 0 - v k * ∑ j : Fin n, α (k.succAbove j) * v (k.succAbove j) := by rw [hmul]
          _ = - v k * ∑ j : Fin n, α (k.succAbove j) * v (k.succAbove j) := by ring
      show lift (k.removeNth α) = α
      unfold lift
      have hsum_rem : (∑ j : Fin n, k.removeNth α j * v (k.succAbove j)) =
          ∑ j : Fin n, α (k.succAbove j) * v (k.succAbove j) := rfl
      rw [hsum_rem, ← hαk]
      simp
    · rintro ⟨β, rfl⟩
      unfold dot lift
      rw [Fin.sum_univ_succAbove _ k]
      have hsame : k.insertNth (α := fun _ => ZMod 3)
          (-v k * ∑ i : Fin n, β i * v (k.succAbove i)) β k =
          -v k * ∑ i : Fin n, β i * v (k.succAbove i) :=
        Fin.insertNth_apply_same (α := fun _ => ZMod 3) k _ β
      rw [hsame]
      have htail : (∑ j : Fin n, k.insertNth (α := fun _ => ZMod 3)
          (-v k * ∑ i : Fin n, β i * v (k.succAbove i)) β (k.succAbove j) *
          v (k.succAbove j)) = ∑ j : Fin n, β j * v (k.succAbove j) := by
        refine sum_congr rfl fun j _ => ?_
        have hs : k.insertNth (α := fun _ => ZMod 3)
            (-v k * ∑ i : Fin n, β i * v (k.succAbove i)) β (k.succAbove j) = β j :=
          Fin.insertNth_apply_succAbove (α := fun _ => ZMod 3) k _ β j
        rw [hs]
      rw [htail]
      have hvv : v k * v k = 1 := zmod3_mul_self_eq_one (v k) hk
      calc (-v k * ∑ j : Fin n, β j * v (k.succAbove j)) * v k +
            ∑ j : Fin n, β j * v (k.succAbove j)
          = (1 - v k * v k) * ∑ j : Fin n, β j * v (k.succAbove j) := by ring
        _ = 0 := by rw [hvv, sub_self, zero_mul]
  have hinj : Function.Injective lift := by
    intro β₁ β₂ h12
    have hrem := congrArg k.removeNth h12
    simpa [lift, Fin.removeNth_insertNth] using hrem
  rw [h_eq, card_image_of_injective _ hinj]
  simp [Fintype.card_pi]

/-- Exact count of nonzero functionals orthogonal to `v ≠ 0`: `3^n - 1`. -/
theorem card_orthog_nonZeroDuals {n : ℕ} {v : Point (n + 1)} (hv : v ≠ 0) :
    ((univ.erase (0 : Point (n + 1))).filter (fun α => dot α v = 0)).card = 3 ^ n - 1 := by
  have hfilter : (univ.erase (0 : Point (n + 1))).filter (fun α => dot α v = 0) =
      (univ.filter (fun α : Point (n + 1) => dot α v = 0)).erase 0 := by
    ext α
    simp only [mem_filter, mem_erase, mem_univ, and_true]
    tauto
  rw [hfilter, card_erase_of_mem]
  · rw [card_orthog_duals hv]
  · simp [dot_zero_left]

lemma card_nonZeroDuals (m : ℕ) :
    (univ.erase (0 : Point m)).card = 3 ^ m - 1 := by
  rw [card_erase_of_mem (mem_univ 0)]
  simp [Fintype.card_pi]

lemma cast_card_nonZeroDuals (n : ℕ) :
    ((univ.erase (0 : Point (n + 1))).card : ℤ) = 3 ^ (n + 1) - 1 := by
  rw [card_nonZeroDuals]
  have h1 : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow (n + 1) 3 (by decide)
  exact Int.ofNat_sub h1

lemma cast_card_orthog_nonZeroDuals {n : ℕ} {v : Point (n + 1)} (hv : v ≠ 0) :
    (((univ.erase (0 : Point (n + 1))).filter (fun α => dot α v = 0)).card : ℤ) = 3 ^ n - 1 := by
  rw [card_orthog_nonZeroDuals hv]
  have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  exact Int.ofNat_sub h1

/-- For a fixed functional `α`, the number of ordered pairs `(x, y) ∈ s ×ˢ s` in the same
fiber equals `a₀² + a₁² + a₂²`. -/
lemma card_same_fiber_pairs {m : ℕ} (s : Finset (Point m)) (α : Point m) :
    (((s ×ˢ s).filter (fun p => dot α p.1 = dot α p.2)).card : ℤ) =
      fiberZ s α 0 ^ 2 + fiberZ s α 1 ^ 2 + fiberZ s α 2 ^ 2 := by
  let P := (s ×ˢ s).filter (fun p => dot α p.1 = dot α p.2)
  have hpart : P.card = ∑ t : ZMod 3, (P.filter (fun p => dot α p.1 = t)).card := by
    simpa using (sum_card_fiberwise_eq_card_filter P (univ : Finset (ZMod 3)) (fun p => dot α p.1)).symm
  have hbox (t : ZMod 3) :
      P.filter (fun p => dot α p.1 = t) = fiber s α t ×ˢ fiber s α t := by
    ext ⟨x, y⟩
    simp only [P, fiber, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxt⟩
      exact ⟨⟨hx, hxt⟩, ⟨hy, hxy.symm.trans hxt⟩⟩
    · rintro ⟨⟨hx, hxt⟩, ⟨hy, hyt⟩⟩
      exact ⟨⟨⟨hx, hy⟩, hxt.trans hyt.symm⟩, hxt⟩
  have hnat : P.card =
      (fiber s α 0).card ^ 2 + (fiber s α 1).card ^ 2 + (fiber s α 2).card ^ 2 := by
    rw [hpart, sum_zmod3]
    simp only [hbox, card_product, sq]
  unfold fiberZ
  exact_mod_cast hnat

/-- General Hyperplane Quadratic Double-Counting Identity (`∀ n`, any `s ⊆ 𝔽₃^(n+1)`):
`∑_{α ≠ 0} (a₀(α)² + a₁(α)² + a₂(α)²) = (3^n - 1) |s|² + 2 · 3^n |s|`. -/
theorem hyperplane_quadratic_sum {n : ℕ} (s : Finset (Point (n + 1))) :
    ∑ α ∈ univ.erase (0 : Point (n + 1)),
      (fiberZ s α 0 ^ 2 + fiberZ s α 1 ^ 2 + fiberZ s α 2 ^ 2) =
      (3 ^ n - 1 : ℤ) * (s.card : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (s.card : ℤ) := by
  let D := univ.erase (0 : Point (n + 1))
  have hlhs : ∑ α ∈ D, (fiberZ s α 0 ^ 2 + fiberZ s α 1 ^ 2 + fiberZ s α 2 ^ 2) =
      ∑ p ∈ s ×ˢ s, ((D.filter (fun α => dot α (p.1 - p.2) = 0)).card : ℤ) := by
    calc ∑ α ∈ D, (fiberZ s α 0 ^ 2 + fiberZ s α 1 ^ 2 + fiberZ s α 2 ^ 2)
        = ∑ α ∈ D, (((s ×ˢ s).filter (fun p => dot α p.1 = dot α p.2)).card : ℤ) := by
            refine sum_congr rfl fun α _ => (card_same_fiber_pairs s α).symm
      _ = ∑ α ∈ D, ∑ p ∈ s ×ˢ s, (if dot α p.1 = dot α p.2 then (1 : ℤ) else 0) := by
            refine sum_congr rfl fun α _ => ?_
            simp [sum_boole]
      _ = ∑ p ∈ s ×ˢ s, ∑ α ∈ D, (if dot α (p.1 - p.2) = 0 then (1 : ℤ) else 0) := by
            rw [sum_comm]
            refine sum_congr rfl fun p _ => sum_congr rfl fun α _ => ?_
            simp [dot_sub_right, sub_eq_zero]
      _ = ∑ p ∈ s ×ˢ s, ((D.filter (fun α => dot α (p.1 - p.2) = 0)).card : ℤ) := by
            refine sum_congr rfl fun p _ => ?_
            simp [sum_boole]
  rw [hlhs]
  have hsplit : ∑ p ∈ s ×ˢ s, ((D.filter (fun α => dot α (p.1 - p.2) = 0)).card : ℤ) =
      ∑ p ∈ s ×ˢ s, ((3 ^ n - 1 : ℤ) + if p.1 = p.2 then 2 * (3 ^ n : ℤ) else 0) := by
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 = p.2
    · simp only [hp, sub_self, ↓reduceIte]
      have hall : D.filter (fun α => dot α 0 = 0) = D :=
        filter_true_of_mem fun α _ => dot_zero_right α
      rw [hall]
      have hc : (D.card : ℤ) = 3 ^ (n + 1) - 1 := cast_card_nonZeroDuals n
      rw [hc]
      ring
    · simp only [hp, ↓reduceIte, add_zero]
      exact cast_card_orthog_nonZeroDuals (sub_ne_zero.mpr hp)
  rw [hsplit, sum_add_distrib, sum_const, sum_ite, sum_const, sum_const_zero, add_zero]
  have hdiag : ((s ×ˢ s).filter (fun p => p.1 = p.2)).card = s.card := by
    have heq : (s ×ˢ s).filter (fun p => p.1 = p.2) = s.image (fun x => (x, x)) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, mem_image]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨w, hw, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨⟨hw, hw⟩, rfl⟩
    rw [heq, card_image_of_injective _ fun a b h => (Prod.mk.inj h).1]
  simp only [card_product, hdiag, nsmul_eq_mul]
  push_cast
  ring

/-- The 9 zero-sum triples in `(ZMod 3)³` expand a function `g : (ZMod 3)³ → ℤ`. -/
lemma sum_zmod3_zero_triples (a : ZMod 3 → ℤ) :
    ∑ u ∈ ((univ : Finset (ZMod 3)) ×ˢ ((univ : Finset (ZMod 3)) ×ˢ (univ : Finset (ZMod 3)))).filter
      (fun u => u.1 + u.2.1 + u.2.2 = 0),
      a u.1 * a u.2.1 * a u.2.2 =
      a 0 ^ 3 + a 1 ^ 3 + a 2 ^ 3 + 6 * a 0 * a 1 * a 2 := by
  have huniv : ((univ : Finset (ZMod 3)) ×ˢ ((univ : Finset (ZMod 3)) ×ˢ (univ : Finset (ZMod 3)))).filter
      (fun u => u.1 + u.2.1 + u.2.2 = 0) =
      {(0, (0, 0)), (1, (1, 1)), (2, (2, 2)),
       (0, (1, 2)), (0, (2, 1)), (1, (0, 2)),
       (1, (2, 0)), (2, (0, 1)), (2, (1, 0))} := by decide
  rw [huniv]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

/-- For a fixed functional `α`, the number of ordered triples `(x, y, z) ∈ s³` satisfying
`dot α (x + y + z) = 0` equals `a₀³ + a₁³ + a₂³ + 6 a₀ a₁ a₂`. -/
lemma card_zero_dot_triples {m : ℕ} (s : Finset (Point m)) (α : Point m) :
    (((s ×ˢ (s ×ˢ s)).filter (fun t => dot α (t.1 + t.2.1 + t.2.2) = 0)).card : ℤ) =
      fiberZ s α 0 ^ 3 + fiberZ s α 1 ^ 3 + fiberZ s α 2 ^ 3 +
        6 * fiberZ s α 0 * fiberZ s α 1 * fiberZ s α 2 := by
  let T := (s ×ˢ (s ×ˢ s)).filter (fun t => dot α (t.1 + t.2.1 + t.2.2) = 0)
  let Z3 := ((univ : Finset (ZMod 3)) ×ˢ ((univ : Finset (ZMod 3)) ×ˢ (univ : Finset (ZMod 3)))).filter
      (fun u => u.1 + u.2.1 + u.2.2 = 0)
  let lvl (t : Point m × (Point m × Point m)) : ZMod 3 × (ZMod 3 × ZMod 3) :=
    (dot α t.1, (dot α t.2.1, dot α t.2.2))
  have hmaps : ∀ t ∈ T, lvl t ∈ Z3 := by
    intro ⟨x, y, z⟩ ht
    have ht' := mem_filter.mp ht
    simp only [Z3, lvl, mem_filter, mem_product, mem_univ, true_and]
    rw [← dot_add_right, ← dot_add_right]
    exact ht'.2
  have hpart : T.card = ∑ u ∈ Z3, (T.filter (fun t => lvl t = u)).card :=
    (card_eq_sum_card_fiberwise hmaps)
  have hbox : ∀ u ∈ Z3,
      T.filter (fun t => lvl t = u) =
        fiber s α u.1 ×ˢ (fiber s α u.2.1 ×ˢ fiber s α u.2.2) := by
    intro ⟨u0, u1, u2⟩ hu
    have hu0 : u0 + u1 + u2 = 0 := (mem_filter.mp hu).2
    ext ⟨x, y, z⟩
    simp only [T, lvl, fiber, mem_filter, mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx, hy, hz⟩, _⟩, rfl, rfl, rfl⟩
      exact ⟨⟨hx, rfl⟩, ⟨hy, rfl⟩, ⟨hz, rfl⟩⟩
    · rintro ⟨⟨hx, h0⟩, ⟨hy, h1⟩, ⟨hz, h2⟩⟩
      refine ⟨⟨⟨hx, hy, hz⟩, ?_⟩, h0, h1, h2⟩
      rw [dot_add_right, dot_add_right, h0, h1, h2, hu0]
  have hnat : (T.card : ℤ) = ∑ u ∈ Z3, fiberZ s α u.1 * fiberZ s α u.2.1 * fiberZ s α u.2.2 := by
    rw [hpart, Nat.cast_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [hbox u hu, card_product, card_product]
    unfold fiberZ
    push_cast
    ring
  rw [hnat]
  exact sum_zmod3_zero_triples (fiberZ s α)

/-- General Hyperplane Cubic 3-AP Double-Counting Identity (`∀ n`, any cap `s ⊆ 𝔽₃^(n+1)`):
`∑_{α ≠ 0} ϕ₃(a₀(α), a₁(α), a₂(α)) = 2 · (3^(n+1) |s| - |s|³)`. -/
theorem hyperplane_cubic_sum {n : ℕ} {s : Finset (Point (n + 1))} (hs : IsCap s) :
    ∑ α ∈ univ.erase (0 : Point (n + 1)),
      phi3 (fiberZ s α 0) (fiberZ s α 1) (fiberZ s α 2) =
      2 * ((3 ^ (n + 1) : ℤ) * (s.card : ℤ) - (s.card : ℤ) ^ 3) := by
  let D := univ.erase (0 : Point (n + 1))
  have hN0_sum : ∑ α ∈ D,
      (fiberZ s α 0 ^ 3 + fiberZ s α 1 ^ 3 + fiberZ s α 2 ^ 3 +
        6 * fiberZ s α 0 * fiberZ s α 1 * fiberZ s α 2) =
      (3 ^ n - 1 : ℤ) * (s.card : ℤ) ^ 3 + 2 * (3 ^ n : ℤ) * (s.card : ℤ) := by
    calc ∑ α ∈ D, (fiberZ s α 0 ^ 3 + fiberZ s α 1 ^ 3 + fiberZ s α 2 ^ 3 +
          6 * fiberZ s α 0 * fiberZ s α 1 * fiberZ s α 2)
        = ∑ α ∈ D, (((s ×ˢ (s ×ˢ s)).filter (fun t => dot α (t.1 + t.2.1 + t.2.2) = 0)).card : ℤ) := by
            refine sum_congr rfl fun α _ => (card_zero_dot_triples s α).symm
      _ = ∑ α ∈ D, ∑ t ∈ s ×ˢ (s ×ˢ s), (if dot α (t.1 + t.2.1 + t.2.2) = 0 then (1 : ℤ) else 0) := by
            refine sum_congr rfl fun α _ => by simp [sum_boole]
      _ = ∑ t ∈ s ×ˢ (s ×ˢ s), ∑ α ∈ D, (if dot α (t.1 + t.2.1 + t.2.2) = 0 then (1 : ℤ) else 0) := by
            rw [sum_comm]
      _ = ∑ t ∈ s ×ˢ (s ×ˢ s), ((D.filter (fun α => dot α (t.1 + t.2.1 + t.2.2) = 0)).card : ℤ) := by
            refine sum_congr rfl fun t _ => by simp [sum_boole]
      _ = ∑ t ∈ s ×ˢ (s ×ˢ s),
            ((3 ^ n - 1 : ℤ) + if t.1 + t.2.1 + t.2.2 = 0 then 2 * (3 ^ n : ℤ) else 0) := by
            refine sum_congr rfl fun t _ => ?_
            by_cases ht : t.1 + t.2.1 + t.2.2 = 0
            · simp only [ht, ↓reduceIte]
              have hall : D.filter (fun α => dot α 0 = 0) = D :=
                filter_true_of_mem fun α _ => dot_zero_right α
              rw [hall, cast_card_nonZeroDuals]
              ring
            · simp only [ht, ↓reduceIte, add_zero]
              exact cast_card_orthog_nonZeroDuals ht
      _ = (3 ^ n - 1 : ℤ) * (s.card : ℤ) ^ 3 + 2 * (3 ^ n : ℤ) * (s.card : ℤ) := by
            rw [sum_add_distrib, sum_const, sum_ite, sum_const, sum_const_zero, add_zero]
            rw [card_zero_sum_triples_eq_card hs]
            simp only [card_product, nsmul_eq_mul]
            push_cast
            ring
  have hterm : ∀ α ∈ D,
      phi3 (fiberZ s α 0) (fiberZ s α 1) (fiberZ s α 2) =
        3 * (fiberZ s α 0 ^ 3 + fiberZ s α 1 ^ 3 + fiberZ s α 2 ^ 3 +
          6 * fiberZ s α 0 * fiberZ s α 1 * fiberZ s α 2) - (s.card : ℤ) ^ 3 := by
    intro α _
    rw [← cubic_3ap_factorization, fiberZ_sum]
  rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum, hN0_sum, sum_const]
  simp only [nsmul_eq_mul]
  rw [cast_card_nonZeroDuals]
  ring

/-- General 1-Step Integer Farkas Dual Bounding Theorem (`∀ n`):
Given `UpperBound n R` and an integer dual certificate `(qWeight, cWeight, mu)` verifying
`qWeight * (a₀² + a₁² + a₂²) + cWeight * ϕ₃(a₀, a₁, a₂) ≥ mu` on all bounded compositions
`a₀ + a₁ + a₂ = M` (`aᵢ ≤ R`) with strict global violation against the quadratic + cubic RHS,
every cap in `𝔽₃^(n+1)` has size at most `M - 1`. -/
theorem hyperplane_farkas_upperBound {n R M : ℕ} (hM : 1 ≤ M)
    (hu : UpperBound n R)
    (qWeight cWeight mu : ℤ)
    (hcert : ∀ a0 a1 a2 : Fin (R + 1),
      a0.val + a1.val + a2.val = M →
      mu ≤ qWeight * ((a0.val : ℤ) ^ 2 + (a1.val : ℤ) ^ 2 + (a2.val : ℤ) ^ 2) +
           cWeight * phi3 (a0.val : ℤ) (a1.val : ℤ) (a2.val : ℤ))
    (hstrict :
      qWeight * ((3 ^ n - 1 : ℤ) * (M : ℤ) ^ 2 + 2 * (3 ^ n : ℤ) * (M : ℤ)) +
      cWeight * (2 * ((3 ^ (n + 1) : ℤ) * (M : ℤ) - (M : ℤ) ^ 3)) <
      (3 ^ (n + 1) - 1 : ℤ) * mu) :
    UpperBound (n + 1) (M - 1) := by
  intro s0 hs0
  by_contra! hgt
  obtain ⟨s, hsub, hcard⟩ := exists_subset_card_eq (show M ≤ s0.card by omega)
  have hs : IsCap s := fun x hx y hy z hz => hs0 x (hsub hx) y (hsub hy) z (hsub hz)
  let D := univ.erase (0 : Point (n + 1))
  have hpoint : ∀ α ∈ D,
      mu ≤ qWeight * (fiberZ s α 0 ^ 2 + fiberZ s α 1 ^ 2 + fiberZ s α 2 ^ 2) +
           cWeight * phi3 (fiberZ s α 0) (fiberZ s α 1) (fiberZ s α 2) := by
    intro α hα
    have hα0 : α ≠ 0 := (mem_erase.mp hα).1
    let f0 : Fin (R + 1) := ⟨(fiber s α 0).card, Nat.lt_succ_of_le (fiber_upperBound hu hs hα0 0)⟩
    let f1 : Fin (R + 1) := ⟨(fiber s α 1).card, Nat.lt_succ_of_le (fiber_upperBound hu hs hα0 1)⟩
    let f2 : Fin (R + 1) := ⟨(fiber s α 2).card, Nat.lt_succ_of_le (fiber_upperBound hu hs hα0 2)⟩
    have hsum : f0.val + f1.val + f2.val = M := (fiber_card_sum s α).trans hcard
    simpa [f0, f1, f2, fiberZ] using hcert f0 f1 f2 hsum
  have hsum_ge : ∑ _α ∈ D, mu ≤
      ∑ α ∈ D, (qWeight * (fiberZ s α 0 ^ 2 + fiberZ s α 1 ^ 2 + fiberZ s α 2 ^ 2) +
                cWeight * phi3 (fiberZ s α 0) (fiberZ s α 1) (fiberZ s α 2)) :=
    sum_le_sum hpoint
  rw [sum_const, nsmul_eq_mul, cast_card_nonZeroDuals] at hsum_ge
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hyperplane_quadratic_sum s, hyperplane_cubic_sum hs, hcard] at hsum_ge
  omega

end CapSetFlag
