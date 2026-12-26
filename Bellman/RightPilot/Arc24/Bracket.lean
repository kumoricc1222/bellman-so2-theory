import Bellman.RightPilot.Arc24.PointChecks
import Bellman.RightPilot.Arc24.Original

open Set
namespace Bellman.RightPilot.Arc24.Band
open Continue25.Contact

/-- Isolation by two independent singleton parameter certificates for
the S24 numerator, transferred to the S25 force threshold. -/
theorem threshold_bounds :
    threshold ∈ Ioo (2130149/10000000:ℝ) (21301505/100000000) := by
  have hl : (2130149/10000000:ℝ) ∈ interval := by norm_num [interval,mem_Icc]
  have hr : (21301505/100000000:ℝ) ∈ interval := by norm_num [interval,mem_Icc]
  constructor
  · apply lt_of_not_ge
    intro h
    have hd := num_decreases.antitoneOn threshold_mem hl h
    rw [num_zero] at hd
    exact (not_le_of_gt left_sign) hd
  · apply lt_of_not_ge
    intro h
    have hd := num_decreases.antitoneOn hr threshold_mem h
    rw [num_zero] at hd
    exact (not_le_of_gt right_sign) hd

end Bellman.RightPilot.Arc24.Band
