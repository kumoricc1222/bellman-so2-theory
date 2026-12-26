import Bellman.RightPilot.Continue25.ArcLower
import Bellman.RightPilot.Continue25.MassSlope
import Bellman.RightPilot.Continue25.SweepSums
import Bellman.RightPilot.Continue25.Samples
import Bellman.RightPilot.Arc25.ExactShared

open Set Bellman.SO2
namespace Bellman.RightPilot
open Arc25.Atlas

namespace Continue25

/-- The finite price, angle and order checks apply down to 1707/8000.
The two remaining hypotheses describe the endpoint forces of the arc. -/
theorem finite_gates {z : ℝ} (lo : 1707/8000 ≤ z) (hi : z ≤ 237/1000) :
    (∀ g < 8, Fixed.CapAt z (arcMass z) g) ∧
    (∀ σ ∈ Icc (0:ℝ) (513/1000), ∃ w, ValidFor z σ (arcMass z) w) := by
  obtain ⟨hp,hm⟩ := price_bounds samples_ok
    Continue25.mass_strictAntiOn.antitoneOn lo hi
  refine ⟨hp, ?_⟩
  intro σ hs
  obtain ⟨i,hw⟩ := sweep_valid_sum (by linarith only [lo]) hi hs.1 hs.2 hm
  exact ⟨_,hw⟩

theorem exact_arc {z : ℝ} (lo : 221/1000 ≤ z) (hi : z ≤ crossing) :
    Solves z (arcPath z) (arcLength z) := by
  rcases le_total z (237/1000) with hz|hz
  · obtain ⟨hp,hm⟩ := finite_gates (by linarith only [lo]) hz
    exact arc_of_gates lo hz hp hm
  · exact Arc25.exact_arc hz hi

end Continue25

/-- Exact optimal value and a realizing path, with boundary contact
counted as escape and all rectifiable continuous competitors allowed. -/
theorem solution_from_221_1000 {z : ℝ} (lo : 221/1000 ≤ z) (hi : z ≤ 1/2) :
    Solves z (solution25 z).1 (solution25 z).2 := by
  rcases le_total z crossing with h|h
  · simpa only [solution25, if_pos h] using Continue25.exact_arc lo h
  · exact solution_from_237_1000 (by linarith only [h,crossing_spec.1.1]) hi

end Bellman.RightPilot
