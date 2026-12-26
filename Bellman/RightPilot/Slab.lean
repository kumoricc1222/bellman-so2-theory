import Bellman.RightPilot.Edge
import Bellman.RightPilot.Upper
import Bellman.RightPilot.SmallAngle
import Bellman.RightPilot.LargeCoverage

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot

/-- The moving normal works all the way to the weight event, even when
the coefficient of the old fixed forest has the wrong sign. -/
theorem exact_below_event {z : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) :
    Solves z (zPath z) (totalLength z) := by
  apply solve_of_weights a b
  · exact fun σ hs => ⟨small z σ, small_valid a b hs⟩
  · intro σ hs
    exact Large.large_exists a b (by norm_num; exact hs.1) (by norm_num; exact hs.2)

/-- The same root and realizing curve apply on both sides of the weight event. -/
theorem exact26_from_six_25 {z : ℝ} (h : 6/25 ≤ z) (u : z ≤ 1/4) :
    Solves z (zPath z) (totalLength z) := by
  rcases le_total z zEvent with j | j
  · exact exact_below_event h j
  · exact exact26 j u

/-- Attainment and comparison with all rectifiable competitors in the
orientation-preserving model, with both ends included. -/
theorem solution_from_six_25 {z : ℝ} (h : 6/25 ≤ z) (u : z ≤ 1/2) :
    Solves z (solution z).1 (solution z).2 := by
  rcases le_total z zEvent with j | j
  · have x := j.trans zEvent_mem_slab.2
    simp only [solution, dif_pos x]
    exact exact_below_event h j
  · exact upper_solution j u

end Bellman.RightPilot
