import Bellman.RightPilot.Decreasing
import Bellman.RightPilot.SmallDerivativeBounds

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot

/-- Every small angle, including the equality face at zero and the common
boundary at 1/100, admits the explicit five weights. -/
theorem small_valid {z σ : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) (hs : σ ∈ Icc (0:ℝ) (1/100)) :
    ValidWeights z σ (small z σ) :=
  small_of_decreasing a b hs (fun _ h => SmallDerivative.critical_neg a b h)

end Bellman.RightPilot
