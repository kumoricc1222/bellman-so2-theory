import Bellman.Calibration.Velocity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Filter Set
open scoped Topology Interval
namespace Bellman.Calibration

private theorem primitive_deriv (P : ℝ → ℂ) (hP : Continuous P) (a b : ℝ) :
    HasDerivAt (fun x => ∫ t in a..x, P t) (P b) b := by
  exact intervalIntegral.integral_hasDerivAt_right
    (hP.intervalIntegrable _ _) hP.stronglyMeasurable.stronglyMeasurableAtFilter hP.continuousAt

private theorem shifted_integral (P : ℝ → ℂ) (hP : Continuous P) (a b t : ℝ) :
    (∫ x in a..b, P (x+t) - P x) =
      ((∫ x in a..b+t, P x) - ∫ x in a..b, P x) - ∫ x in a..a+t, P x := by
  have ht : IntervalIntegrable (fun x => P (x+t)) volume a b :=
    (hP.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ht (hP.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right]
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hP.intervalIntegrable (μ := volume) a (a+t))
    (hP.intervalIntegrable (μ := volume) (a+t) (b+t))
  rw [← he]
  abel

/-- The right difference quotients of a unit-Lipschitz path converge in
    integral on each bounded interval. -/
theorem slope_integral_tendsto (P : ℝ → ℂ) (hP : LipschitzWith 1 P)
    (a b : ℝ) :
    Tendsto (fun t : ℝ => ∫ x, t⁻¹ • (P (x+t) - P x)
      ∂((volume : Measure ℝ).restrict (Ioc a b))) (𝓝[>] 0)
      (𝓝 (∫ x, deriv P x ∂((volume : Measure ℝ).restrict (Ioc a b)))) := by
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc a b)) :=
    ⟨by simp⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · filter_upwards [] with t
    exact ((hP.continuous.comp (continuous_id.add continuous_const)).sub
      hP.continuous).const_smul _ |>.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [] with x
    have h := hP.dist_le_mul (x+t) x
    rw [dist_eq_norm, dist_eq_norm] at h
    simp only [NNReal.coe_one, one_mul, add_sub_cancel_left] at h
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
    exact (inv_mul_le_iff₀ ht).2 (by have ht' : 0 < t := ht; simpa [abs_of_pos ht'] using h)
  · exact integrable_const _
  · filter_upwards [ae_restrict_of_ae (velocity_exists_le P hP)] with x hx
    exact hx.1.tendsto_slope_zero_right
/-- Fundamental theorem for a unit-Lipschitz planar path on a bounded interval. -/
theorem lipschitz_displacement (P : ℝ → ℂ) (hP : LipschitzWith 1 P)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, deriv P x) = P b - P a := by
  have hb : HasDerivAt (fun t : ℝ => ∫ x in a..b+t, P x) (P b) 0 := by
    have hf : HasDerivAt (fun x => ∫ y in a..x, P y) (P b) ((fun t : ℝ => b+t) 0) := by
      simpa using primitive_deriv P hP.continuous a b
    have hg : HasDerivAt (fun t : ℝ => b+t) 1 0 := (hasDerivAt_id 0).const_add b
    simpa [Function.comp_def] using hf.scomp 0 hg
  have ha : HasDerivAt (fun t : ℝ => ∫ x in a..a+t, P x) (P a) 0 := by
    have hf : HasDerivAt (fun x => ∫ y in a..x, P y) (P a) ((fun t : ℝ => a+t) 0) := by
      simpa using primitive_deriv P hP.continuous a a
    have hg : HasDerivAt (fun t : ℝ => a+t) 1 0 := (hasDerivAt_id 0).const_add a
    simpa [Function.comp_def] using hf.scomp 0 hg
  have hh := ((hb.sub_const (∫ x in a..b, P x)).sub ha).tendsto_slope_zero_right
  have he (t : ℝ) :
      t⁻¹ • (((∫ x in a..b+(0+t), P x) - ∫ x in a..b, P x) -
        (∫ x in a..a+(0+t), P x) -
        (((∫ x in a..b+0, P x) - ∫ x in a..b, P x) - ∫ x in a..a+0, P x)) =
      ∫ x in a..b, t⁻¹ • (P (x+t) - P x) := by
    rw [intervalIntegral.integral_smul]
    simp only [zero_add, add_zero, sub_self, intervalIntegral.integral_same, sub_zero]
    rw [shifted_integral P hP.continuous]
  have hh' : Tendsto (fun t : ℝ => ∫ x in a..b, t⁻¹ • (P (x+t) - P x))
      (𝓝[>] 0) (𝓝 (P b - P a)) := by
    convert hh using 1
    ext t
    exact (he t).symm
  have hl := slope_integral_tendsto P hP a b
  simp only [← intervalIntegral.integral_of_le hab] at hl
  exact tendsto_nhds_unique hl hh'
end Bellman.Calibration









