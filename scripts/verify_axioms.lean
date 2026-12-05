import CapSetFlag

open CapSetFlag

-- 0. Definitional compatibility check with `LeapsInBounds.CapSet`:
example {n : ℕ} (s : Finset (Fin n → ZMod 3)) :
    IsCap s ↔
      ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0 :=
  Iff.rfl

example (n L : ℕ) :
    LowerBound n L ↔ ∃ s : Finset (Fin n → ZMod 3), IsCap s ∧ L ≤ s.card :=
  Iff.rfl

example (n U : ℕ) :
    UpperBound n U ↔ ∀ s : Finset (Fin n → ZMod 3), IsCap s → s.card ≤ U :=
  Iff.rfl

-- 1. General algebraic & hyperplane double-counting theorems (`∀ n : ℕ`):
#print axioms cap_sum_three_eq_zero_iff
#print axioms card_zero_sum_triples_eq_card
#print axioms cubic_3ap_factorization
#print axioms fiber_card_sum
#print axioms fiber_upperBound
#print axioms card_orthog_duals
#print axioms card_orthog_nonZeroDuals
#print axioms hyperplane_quadratic_sum
#print axioms hyperplane_cubic_sum
#print axioms hyperplane_farkas_upperBound
#print axioms hyperplane_farkas_clamped

-- 2. General codimension-2 12-line affine-plane flag hierarchy theorems (`∀ n : ℕ`):
#print axioms card_indepPairs
#print axioms sum_indepPairs_swap
#print axioms sum_indepPairs_shear
#print axioms sum_indepPairs_shear2
#print axioms row_quadratic_sum
#print axioms row_cubic_sum
#print axioms cross_cubic_sum
#print axioms row_inherits_subcap_predicate
#print axioms codim2_flag_farkas_upperBound
#print axioms codim2_flag_farkas_bucketed
#print axioms codim2_exclude_hyperplane_set
#print axioms gridDualVal_ge_of_checkGridsSymClamped

-- 3. Explicit lower bounds `r(1) ≥ 2 .. r(6) ≥ 112`:
#print axioms lowerBound_1
#print axioms lowerBound_2
#print axioms lowerBound_3
#print axioms lowerBound_4
#print axioms lowerBound_5
#print axioms lowerBound_6

-- 4. Exact pure-kernel Farkas upper bounds `r(0) ≤ 1 .. r(5) ≤ 45` & `n = 6, 7, 8`:
#print axioms upperBound_0
#print axioms upperBound_1
#print axioms upperBound_2
#print axioms upperBound_3
#print axioms upperBound_4
#print axioms upperBound_5
#print axioms upperBound_5_1step
#print axioms upperBound_6_1step
#print axioms upperBound_7_uncond_1step
#print axioms upperBound_8_uncond_1step
#print axioms upperBound_7_of_upperBound_6
#print axioms upperBound_8_of_upperBound_6
#print axioms upperBound_8_of_286
#print axioms upperBound_9_of_286
#print axioms upperBound_10_of_286
