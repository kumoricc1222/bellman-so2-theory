import Bellman.RightPilot.Arc24.LowReduction
import Bellman.RightPilot.Arc24.LowFixed.All
import Bellman.RightPilot.Arc24.LowSweep.All

open Bellman.SO2
namespace Bellman.RightPilot
open Continue25.Contact

namespace Arc24.Joined

/-- Both closed charts use the same S24 path. The prefix force is allowed
to have unit norm at the left endpoint. -/
theorem optimal_from_event {z : ℝ} (lo : Prefix.event ≤ z) (hi : z ≤ threshold) :
    Solves z (candidate z).toContinuousMap (value z) := by
  rcases le_total z (21/100) with h | h
  · have hl := Prefix.event_spec.1.1.le.trans lo
    have hp := MassCap.left_price lo h
    exact optimal_low_of_certificates lo h (LowFixed.fixed_all hl h hp)
      (fun _ hs => LowSweep.sweep_valid hl h hs.1 hs.2 hp)
      (Tail.direct_from_event lo hi)
  · exact optimal h hi

end Arc24.Joined

/-- A realizing path and its exact value for every parameter from the
unique S24 prefix contact up to the isosceles right triangle. -/
theorem solution_from_prefix {z : ℝ} (lo : Arc24.Prefix.event ≤ z) (hi : z ≤ 1/2) :
    Solves z (solution24 z).1 (solution24 z).2 := by
  by_cases h : z ≤ threshold
  · simpa only [solution24, if_pos h] using Arc24.Joined.optimal_from_event lo h
  · simpa only [solution24, if_neg h] using solution_from_contact (lt_of_not_ge h).le hi

end Bellman.RightPilot
