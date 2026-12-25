import Bellman.Calibration.Equality
import Bellman.Calibration.Tail

open MeasureTheory
namespace Bellman.Calibration
open Bellman.SO2

/-- Necessity and sufficiency of both equality conditions in a unit-speed
    calibration, assuming the work identity and the two integrability facts. -/
theorem calibration_equality_iff {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {ν : Measure S} {μ : Measure Ω} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (d Q : S → ℂ) (phi : Ω → ℝ) (R : ℝ)
    (hphi : Integrable phi μ) (hqd : Integrable (fun s => dot (d s) (Q s)) ν)
    (hR : ∀ᵐ ω ∂μ, R ≤ phi ω)
    (hd : ∀ᵐ s ∂ν, ‖d s‖ = 1) (hq : ∀ᵐ s ∂ν, ‖Q s‖ ≤ 1)
    (hw : (∫ ω, phi ω ∂μ) = ∫ s, dot (d s) (Q s) ∂ν) :
    ν.real Set.univ = R * μ.real Set.univ ↔
      (∀ᵐ ω ∂μ, phi ω = R) ∧ (∀ᵐ s ∂ν, Q s = d s) := by
  have hl : (fun s => dot (d s) (Q s)) ≤ᵐ[ν] (fun _ => (1 : ℝ)) := by
    filter_upwards [hd, hq] with s hs ht
    exact (dot_le _ _).trans (by rw [hs, one_mul]; exact ht)
  have h₁ := integral_mono_ae hqd (integrable_const (1 : ℝ)) hl
  have h₂ := integral_mono_ae (integrable_const R) hphi hR
  simp only [integral_const, smul_eq_mul, mul_one] at h₁ h₂
  constructor
  · intro he
    have he' : (∫ ω, phi ω ∂μ) = ∫ _, R ∂μ := by
      rw [integral_const, smul_eq_mul, mul_comm (μ.real _) R]
      rw [hw]
      linarith
    have he'' : (∫ s, dot (d s) (Q s) ∂ν) = ∫ _, (1 : ℝ) ∂ν := by
      rw [integral_const, smul_eq_mul, mul_one]
      rw [← hw]
      rw [integral_const, smul_eq_mul, mul_comm (μ.real _) R] at he'
      linarith
    have hp := (integral_eq_iff_of_ae_le (integrable_const R) hphi hR).mp he'.symm
    have hq' := (integral_eq_iff_of_ae_le hqd (integrable_const (1 : ℝ)) hl).mp he''
    refine ⟨hp.symm, ?_⟩
    filter_upwards [hd, hq, hq'] with s hs ht heq
    have heq' : dot (Q s) (d s) = ‖d s‖ := by
      rw [dot_comm, hs]
      exact heq
    rw [(unit_force_equality _ _ ht (by intro hh; rw [hh, norm_zero] at hs; norm_num at hs)).mp heq', hs]
    simp
  · rintro ⟨hp, hqd'⟩
    exact calibrated_mass_length d Q phi R hw hp hqd' hd

end Bellman.Calibration
