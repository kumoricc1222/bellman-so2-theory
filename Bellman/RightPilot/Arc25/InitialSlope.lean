import Bellman.RightPilot.Arc25.RootSlope
import Bellman.RightPilot.Arc25.Roots0
import Bellman.RightPilot.Arc25.Positive
import Bellman.RightPilot.Arc25.Joined

open Set
namespace Bellman.RightPilot.Arc25.Atlas

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

theorem slope0 : RootSlope.slopeCheck cell0 pre0 = some true := by decide +kernel
theorem slope1 : RootSlope.slopeCheck cell1 pre1 = some true := by decide +kernel
theorem slope2 : RootSlope.slopeCheck cell2 pre2 = some true := by decide +kernel
theorem slope3 : RootSlope.slopeCheck cell3 pre3 = some true := by decide +kernel
theorem slope4 : RootSlope.slopeCheck cell4 pre4 = some true := by decide +kernel
theorem slope5 : RootSlope.slopeCheck cell5 pre5 = some true := by decide +kernel
theorem slope6 : RootSlope.slopeCheck cell6 pre6 = some true := by decide +kernel
theorem slope7 : RootSlope.slopeCheck cell7 pre7 = some true := by decide +kernel
theorem slope8 : RootSlope.slopeCheck cell8 pre8 = some true := by decide +kernel
theorem slope9 : RootSlope.slopeCheck cell9 pre9 = some true := by decide +kernel
theorem slope10 : RootSlope.slopeCheck cell10 pre10 = some true := by decide +kernel
theorem slope11 : RootSlope.slopeCheck cell11 pre11 = some true := by decide +kernel
theorem slope12 : RootSlope.slopeCheck cell12 pre12 = some true := by decide +kernel

/-- The third segment has nonnegative length beyond the end of cell 12. -/
theorem third_nonneg_after_cell12 {z : ℝ}
    (lo : (cell12.Z.rational.hi : ℝ) ≤ z) (hi : z ≤ 119/500) :
    0 ≤ third z (selected z 0) (selected z 1) (selected z 2) := by
  have hl : (87/500 : ℝ) ≤ (cell12.Z.rational.hi : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (show (87/500 : ℚ) ≤ cell12.Z.rational.hi by decide +kernel)
  have hz : (1709/10000 : ℝ) ≤ z := by linarith only [hl, lo]
  obtain ⟨c,hc,hz'⟩ := covers hz hi
  exact third_positive hc (selected_mem hc hz').1 (hl.trans lo)

end Bellman.RightPilot.Arc25.Atlas
