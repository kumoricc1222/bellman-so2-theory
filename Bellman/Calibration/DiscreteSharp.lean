import Bellman.Calibration.EqualityMeasure
open MeasureTheory Set Bellman.SO2
noncomputable section
namespace Bellman.Calibration

/-- Scale out a positive force bound without dividing by any step length
until the step is known to be nonzero. -/
theorem scaled_step_equality {C : ℝ} (hc : 0 < C) (q d : ℂ)
    (hq : ‖q‖ ≤ C) (hd : d ≠ 0) :
    dot q d = C * ‖d‖ ↔ q = C • (‖d‖⁻¹ • d) := by
  have h : ‖C⁻¹ • q‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc,mul_one]
    exact hq
  have e := unit_force_equality _ _ h hd
  rw [smul_dot,mul_comm C⁻¹, ← div_eq_mul_inv, div_eq_iff hc.ne', mul_comm ‖d‖] at e
  rw [e]
  constructor
  · intro he
    rw [← he,smul_inv_smul₀ hc.ne']
  · intro he
    rw [he,inv_smul_smul₀ hc.ne']

/-- Equality between the measured support lower bound and the finite
length upper bound. Zero bound and zero steps require no normalization. -/
theorem discrete_sharp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (φ : Ω → ℝ) (m C : ℝ) (q d : ι → ℂ)
    (hi : Integrable φ μ) (lower : ∀ᵐ w ∂μ, m ≤ φ w)
    (hq : ∀ i, ‖q i‖ ≤ C)
    (work : (∫ w, φ w ∂μ) = ∑ i, dot (q i) (d i)) :
    m * μ.real univ = C * ∑ i, ‖d i‖ ↔
      (∀ᵐ w ∂μ, φ w = m) ∧
      (0 < C → ∀ i, d i ≠ 0 → q i = C • (‖d i‖⁻¹ • d i)) := by
  have hle (i : ι) : dot (q i) (d i) ≤ C * ‖d i‖ :=
    (dot_le _ _).trans (mul_le_mul_of_nonneg_right (hq i) (norm_nonneg _))
  have h₁ := integral_mono_ae (integrable_const m) hi lower
  have hv : (∫ _ : Ω, m ∂μ) = m * μ.real univ := by rw [integral_const,smul_eq_mul,mul_comm]
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
  rw [← hv, Finset.mul_sum]
  constructor
  · intro e
    have h := h₁.antisymm (work.le.trans (h₂.trans e.ge))
    have eq := (integral_eq_iff_of_ae_le (integrable_const m) hi lower).mp h
    have step := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => hle i)).mp
      (work.symm.trans (h.symm.trans e))
    exact ⟨eq.symm,fun hc i hd => (scaled_step_equality hc _ _ (hq i) hd).mp
      (step i (Finset.mem_univ _))⟩
  · rintro ⟨eq,hd⟩
    rw [← integral_congr_ae eq, work]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : d i = 0
    · simp [h]
    by_cases hc : 0 < C
    · exact (scaled_step_equality hc _ _ (hq i) h).mpr (hd hc i h)
    have hz := le_antisymm (not_lt.mp hc) ((norm_nonneg _).trans (hq i))
    have z := norm_eq_zero.mp (((hq i).trans_eq hz).antisymm (norm_nonneg _))
    rw [z,hz,dot_comm,dot_zero,zero_mul]

end Bellman.Calibration
