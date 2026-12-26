import Bellman.RightPilot.Slab
import Bellman.RightPilot.RefinedFixed
import Bellman.RightPilot.RefinedSmall
import Bellman.RightPilot.RefinedLargeCoverage

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot

/-- The 12 fixed groups and the remaining moving template cover every
visit order. This includes all angle endpoints and the case of tied visits. -/
theorem exact_refined {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25) :
    Solves z (zPath z) (totalLength z) := by
  apply Refined.solve_of_angles lo hi
  · exact fun σ hs => ⟨small z σ, Refined.small_valid lo hi hs⟩
  · intro σ hs
    exact RefinedLarge.refined_large_exists lo hi (by norm_num; exact hs.1)
      (by norm_num; exact hs.2)

theorem exact26_from_119_500 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 1/4) :
    Solves z (zPath z) (totalLength z) := by
  rcases le_total z (6/25) with h | h
  · exact exact_refined lo h
  · exact exact26_from_six_25 h hi

/-- The rational endpoint 119/500 is a certificate boundary. No
change of the realizing path is asserted there. -/
theorem solution_from_119_500 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 1/2) :
    Solves z (solution z).1 (solution z).2 := by
  rcases le_total z (6/25) with h | h
  · have e : z ≤ 1/4 := by linarith only [h]
    simp only [solution,dif_pos e]
    exact exact_refined lo h
  · exact solution_from_six_25 h hi

end Bellman.RightPilot
