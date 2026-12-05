module

public import CapSetFlag.ExactDim5

/-!
# Pure-Kernel 1-Step Integer Farkas Propagation from Dimension 7 to Dimensions 8, 9, 10

Proves inside the pure `Lean 4` kernel (`0 sorry`, `0 native_decide`, standard axioms only)
that our 128-bit-integer-certified bound `r(7) ≤ 286` propagates unconditionally via
Theorem 2.3 (`hyperplane_farkas_clamped`) to new upper bounds in dimensions 8, 9, and 10:
* `r(7) ≤ 286 ⟹ r(8) ≤ 759` (improving upon `771` by `12`),
* `r(7) ≤ 286 ⟹ r(9) ≤ 2041` (improving upon `2070` by `29`),
* `r(7) ≤ 286 ⟹ r(10) ≤ 5548` (improving upon `5619` by `71`).
-/

@[expose] public section

namespace CapSetFlag

set_option maxHeartbeats 20000000
set_option maxRecDepth 200000

/-- Pure-kernel 1-step integer Farkas bound `r(7) ≤ 286 ⟹ r(8) ≤ 759` (vs. Versluis `771`). -/
theorem upperBound_8_of_286 (hu7 : UpperBound 7 286) : UpperBound 8 759 :=
  hyperplane_farkas_clamped (n := 7) (R := 286) (M := 760) (by decide) hu7 28521 97 5491262408 rfl (by decide)

/-- Pure-kernel 1-step integer Farkas bound `r(7) ≤ 286 ⟹ r(9) ≤ 2041` (vs. Versluis `2070`). -/
theorem upperBound_9_of_286 (hu7 : UpperBound 7 286) : UpperBound 9 2041 :=
  hyperplane_farkas_clamped (n := 8) (R := 759) (M := 2042) (by decide) (upperBound_8_of_286 hu7) 166383 236 231259391654 rfl (by decide)

/-- Pure-kernel 1-step integer Farkas bound `r(7) ≤ 286 ⟹ r(10) ≤ 5548` (vs. Versluis `5619`). -/
theorem upperBound_10_of_286 (hu7 : UpperBound 7 286) : UpperBound 10 5548 :=
  hyperplane_farkas_clamped (n := 9) (R := 2041) (M := 5549) (by decide) (upperBound_9_of_286 hu7) 990153 575 10162733350403 rfl (by decide)

end CapSetFlag
