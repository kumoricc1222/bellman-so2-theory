import Bellman.Triangle.CircleCuts
import Bellman.Triangle.GridLimit

open Set MeasureTheory Bellman.SO2 Bellman.Calibration
noncomputable section
namespace Bellman.General.Forest

/-- The sum of the norms of all integrated errors is bounded at once. -/
theorem mesh_total (T : Forest) {ι : Type*} [Fintype ι] {μ : Measure ℂ} [IsFiniteMeasure μ]
    (a : ℂ → Fin 3 → ι → ℝ) (r : ℂ → ℂ)
    (hn : ∀ q j i, 0 ≤ a q j i) (hs : ∀ q j, ∑ i, a q j i = 1)
    (hi : ∀ i, Integrable (fun q => assigned (T.source q) (a q) i) μ)
    (hr : ∀ i, Integrable (fun q => assigned (T.source (r q)) (a q) i) μ)
    {δ : ℝ} (hd : ∀ᵐ q ∂μ, ‖q-r q‖ ≤ δ) :
    (∑ i, ‖(∫ q, assigned (T.source q) (a q) i ∂μ) -
      ∫ q, assigned (T.source (r q)) (a q) i ∂μ‖) ≤ T.perimeter*μ.real univ*δ := by
  let d := fun i q => assigned (T.source q) (a q) i - assigned (T.source (r q)) (a q) i
  have id (i : ι) : Integrable (d i) μ := (hi i).sub (hr i)
  calc
    _ ≤ ∑ i, ∫ q, ‖d i q‖ ∂μ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← integral_sub (hi i) (hr i)]
      exact norm_integral_le_integral_norm _
    _ = ∫ q, ∑ i, ‖d i q‖ ∂μ :=
      (integral_finset_sum _ (fun i _ => (id i).norm)).symm
    _ ≤ ∫ _ : ℂ, T.perimeter*δ ∂μ := by
      apply integral_mono_ae (integrable_finset_sum _ fun i _ => (id i).norm) (integrable_const _)
      filter_upwards [hd] with q h
      exact T.joint_error (a q) (hn q) (hs q) h
    _ = _ := by rw [integral_const,smul_eq_mul]; ring

end Bellman.General.Forest
