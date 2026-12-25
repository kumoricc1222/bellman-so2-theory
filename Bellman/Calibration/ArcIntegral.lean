import Mathlib.Analysis.SpecialFunctions.Integrals

open Real
namespace Bellman.Calibration

/-- Coordinates of the integral of constant angular density. -/
theorem angular_integral (c α β : ℝ) :
    ((∫ t in α..β, c * cos t), (∫ t in α..β, c * sin t)) =
      (c * (sin β - sin α), c * (cos α - cos β)) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_sin]

end Bellman.Calibration
