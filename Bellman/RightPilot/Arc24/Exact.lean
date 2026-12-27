import Bellman.RightPilot.Arc24.Gates
import Bellman.RightPilot.Arc24.Tail.Direct

open Set Bellman.SO2
namespace Bellman.RightPilot
open Continue25.Contact

/-- S24 attains the global minimum on the closed interval from 21/100
to the zero-length contact, among all rectifiable escaping curves. -/
theorem Arc24.Joined.optimal {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ threshold) :
    Solves z (Arc24.Joined.candidate z).toContinuousMap (Arc24.Joined.value z) :=
  Arc24.Joined.solves_of_direct lo hi (Arc24.Tail.direct lo hi)

/-- At the shared contact use the S24 parametrization with a zero-length leg. -/
noncomputable def solution24 (z : ℝ) : Curve × ℝ :=
  if z ≤ threshold then ((Arc24.Joined.candidate z).toContinuousMap, Arc24.Joined.value z)
  else solution25 z

theorem solution_from_21_100 {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 1/2) :
    Solves z (solution24 z).1 (solution24 z).2 := by
  by_cases h : z ≤ threshold
  · simpa only [solution24, if_pos h] using Arc24.Joined.optimal lo h
  · simpa only [solution24, if_neg h] using solution_from_contact (lt_of_not_ge h).le hi

end Bellman.RightPilot
