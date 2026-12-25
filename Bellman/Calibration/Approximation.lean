import Bellman.Calibration.Measure

open MeasureTheory
open scoped BigOperators
namespace Bellman.Calibration

/-- Uniform pointwise perturbations control the integrated vector force. -/
theorem integral_error_le {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (f g : Ω → V) (hf : Integrable f μ) (hg : Integrable g μ)
    {δ : ℝ} (h : ∀ᵐ ω ∂μ, ‖f ω - g ω‖ ≤ δ) :
    ‖(∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ‖ ≤ δ * μ.real Set.univ := by
  rw [← integral_sub hf hg]
  exact norm_integral_le_of_norm_le_const h

/-- The error bound applies to each subset, in particular every prefix. -/
theorem subset_error_le {ι V : Type*} [NormedAddCommGroup V]
    (s : Finset ι) (f g : ι → V) (e : ι → ℝ)
    (h : ∀ i ∈ s, ‖f i - g i‖ ≤ e i) :
    ‖(∑ i ∈ s, f i) - ∑ i ∈ s, g i‖ ≤ ∑ i ∈ s, e i := by
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum h)

theorem rotated_source_error (q q' w : ℂ) {δ : ℝ} (h : ‖q-q'‖ ≤ δ) :
    ‖q*w-q'*w‖ ≤ ‖w‖ * δ := by
  rw [← sub_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg w)

/-- Uniform rescaling restores the unit prefix bound. -/
theorem rescale_prefix {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : V) {δ : ℝ} (hδ : 0 ≤ δ) (hv : ‖v‖ ≤ 1+δ) :
    ‖(1+δ)⁻¹ • v‖ ≤ 1 := by
  have hp : 0 < 1+δ := by linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  exact (inv_mul_le_iff₀ hp).2 (by simpa using hv)

end Bellman.Calibration
