import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic

open MeasureTheory
namespace Bellman.Calibration

/-- A unit-Lipschitz planar path has an a.e. derivative of norm at most one. -/
theorem velocity_exists_le (P : ℝ → ℂ) (hP : LipschitzWith 1 P) :
    ∀ᵐ s ∂(volume : Measure ℝ),
      HasDerivAt P (deriv P s) s ∧ ‖deriv P s‖ ≤ 1 := by
  filter_upwards [hP.ae_differentiableAt (μ := volume)] with s hs
  exact ⟨hs.hasDerivAt, by simpa using (norm_deriv_le_of_lipschitz hP (x₀ := s))⟩

end Bellman.Calibration
