import Bellman.RightPilot.Arc25.SharedTransition
import Bellman.RightPilot.Arc25.SharedFixed
import Bellman.RightPilot.Arc25.MassSlope
import Bellman.RightPilot.Arc25.Small
import Bellman.RightPilot.Arc25.SweepCoverage

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.Specialization
namespace Bellman.RightPilot
open Arc25.Atlas

namespace Arc25

/-- On the full overlap no competitor can improve on the shorter witness. -/
theorem exact_shared {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    Solves z (shorter z) (min (arcLength z) (totalLength z)) := by
  apply shared_of_angles lo hi mass_strictAntiOn.antitoneOn
  · exact fun σ hs => ⟨small z σ, small_valid lo hi hs⟩
  · exact fun σ hs => Sweep.sweep_exists lo hi (by norm_num; exact hs.1)
      (by norm_num; exact hs.2)

theorem shared_optimum : SharedOptimum := fun _ lo hi => exact_shared lo hi

theorem exact_arc {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ crossing) :
    Solves z (arcPath z) (arcLength z) := shared_optimum.arc lo hi

theorem exact_zigzag {z : ℝ} (lo : crossing ≤ z) (hi : z ≤ 1/4) :
    Solves z (zPath z) (totalLength z) := shared_optimum.zigzag lo hi

theorem both_at_crossing :
    Solves crossing (arcPath crossing) (arcLength crossing) ∧
    Solves crossing (zPath crossing) (totalLength crossing) :=
  ⟨exact_arc (by linarith only [crossing_spec.1.1]) le_rfl,
    exact_zigzag le_rfl (by linarith only [crossing_spec.1.2])⟩

theorem value_not_differentiable :
    ¬ DifferentiableAt ℝ value crossing :=
  value_not_differentiable_of_eq
    (exact_shared (by linarith only [crossing_spec.1.1]) crossing_spec.1.2.le).value_eq

end Arc25

/-- Exact SO(2) value, an optimal curve and a lower bound against all
rectifiable escapes from z = 237/1000 through the isosceles endpoint. -/
theorem solution_from_237_1000 {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 1/2) :
    Solves z (solution25 z).1 (solution25 z).2 := Arc25.shared_optimum.all lo hi

end Bellman.RightPilot
