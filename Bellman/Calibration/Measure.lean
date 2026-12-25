import Bellman.SO2.FiniteSources
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory
open scoped BigOperators
namespace Bellman.Calibration
open Bellman.SO2

/-- The real scalar product commutes with a Bochner integral. -/
theorem dot_integral_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (v : ℂ) (f : Ω → ℂ) (hf : Integrable f μ) :
    dot v (∫ x, f x ∂μ) = ∫ x, dot v (f x) ∂μ := by
  simp only [dot_eq_re]
  change Complex.reCLM (star v * ∫ x, f x ∂μ) = _
  rw [← integral_const_mul]
  exact (Complex.reCLM.integral_comp_comm (hf.const_mul (star v))).symm

/-- Integrated finite vertex forces. The prefix test is on the common
    integrated forces, so it controls all steps simultaneously. -/
theorem measure_force_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ι : Type*} [Fintype ι]
    (x : ℕ → ℂ) (n : ℕ) (visit : ι → ℕ) (f : ι → Ω → ℂ)
    (hf : ∀ i, Integrable (f i) μ)
    (hv : ∀ i, visit i ≤ n)
    (hb : ∀ᵐ ω ∂μ, ∑ i, f i ω = 0)
    (hp : ∀ k < n, ‖∑ i ∈ (Finset.univ : Finset ι).filter
      (fun i => visit i ≤ k), ∫ ω, f i ω ∂μ‖ ≤ 1)
    (m : ℝ)
    (hl : ∀ᵐ ω ∂μ, m ≤ ∑ i, dot (f i ω) (x (visit i))) :
    m * μ.real Set.univ ≤ ∑ k ∈ Finset.range n, ‖x (k+1)-x k‖ := by
  classical
  let v (i : ι) := ∫ ω, f i ω ∂μ
  have hvb : ∑ i, v i = 0 := by
    dsimp [v]
    rw [← integral_finset_sum _ (fun i _ => hf i)]
    exact integral_eq_zero_of_ae hb
  have hwork : (∑ i, dot (v i) (x (visit i))) =
      ∫ ω, ∑ i, dot (f i ω) (x (visit i)) ∂μ := by
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [dot_comm, dot_integral_right _ _ (hf i)]
      congr 1
      funext ω
      exact dot_comm _ _
    · intro i _
      -- dot is the real part of a product with a fixed coefficient
      have hi : Integrable (fun ω => star (x (visit i)) * f i ω) μ :=
        (hf i).const_mul _
      simpa only [dot_comm (f i _), dot_eq_re] using hi.re
  have hi : Integrable (fun ω => ∑ i, dot (f i ω) (x (visit i))) μ := by
    apply integrable_finset_sum
    intro i _
    have hi' := ((hf i).const_mul (star (x (visit i)))).re
    simpa only [dot_comm (f i _), dot_eq_re] using hi'
  have hl' := integral_mono_ae (integrable_const m) hi hl
  rw [integral_const] at hl'
  have h := finite_sources_work_le x visit v n 1 hv hvb hp
  rw [hwork, one_mul] at h
  simpa only [smul_eq_mul, mul_comm (μ.real Set.univ)] using hl'.trans h

end Bellman.Calibration
