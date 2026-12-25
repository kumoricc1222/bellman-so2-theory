import Bellman.Calibration.Measure
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
namespace Bellman.Calibration
open Bellman.SO2

/-- Fubini for a triangular time region. The two integrability hypotheses
    on sections and the product hypothesis make the exchange explicit. -/
theorem tail_work_fubini {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    [LinearOrder T] {ν : Measure T} {μ : Measure Ω} [SFinite ν] [SFinite μ]
    (τ : Ω → T) (d : T → ℂ) (v : Ω → ℂ)
    (hv : ∀ s, Integrable (fun ω => if s < τ ω then v ω else 0) μ)
    (hd : ∀ ω, Integrable (fun s => if s < τ ω then d s else 0) ν)
    (hprod : Integrable
      (Function.uncurry (fun s ω => if s < τ ω then dot (d s) (v ω) else 0))
      (ν.prod μ)) :
    (∫ s, dot (d s) (∫ ω, (if s < τ ω then v ω else 0) ∂μ) ∂ν) =
      ∫ ω, dot (v ω) (∫ s, (if s < τ ω then d s else 0) ∂ν) ∂μ := by
  classical
  calc
    _ = ∫ s, ∫ ω, (if s < τ ω then dot (d s) (v ω) else 0) ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with s
      rw [dot_integral_right _ _ (hv s)]
      apply integral_congr_ae
      filter_upwards [] with ω
      split_ifs <;> simp
    _ = ∫ ω, ∫ s, (if s < τ ω then dot (d s) (v ω) else 0) ∂ν ∂μ :=
      integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [dot_integral_right _ _ (hd ω)]
      apply integral_congr_ae
      filter_upwards [] with s
      split_ifs <;> simp [dot_comm]

/-- The tail identity for a path represented by its integrated velocity.
    The displacement representation is the fundamental theorem of calculus
    for the chosen parametrization and time measure. -/
theorem tail_path_work {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    [LinearOrder T] {ν : Measure T} {μ : Measure Ω} [SFinite ν] [SFinite μ]
    (τ : Ω → T) (d : T → ℂ) (v : Ω → ℂ) (P : T → ℂ) (p₀ : ℂ)
    (hv : Integrable v μ) (hb : (∫ ω, v ω ∂μ) = 0)
    (hv' : ∀ s, Integrable (fun ω => if s < τ ω then v ω else 0) μ)
    (hd : ∀ ω, Integrable (fun s => if s < τ ω then d s else 0) ν)
    (hprod : Integrable
      (Function.uncurry (fun s ω => if s < τ ω then dot (d s) (v ω) else 0))
      (ν.prod μ))
    (hP : ∀ ω, (∫ s, (if s < τ ω then d s else 0) ∂ν) = P (τ ω) - p₀)
    (hwork : Integrable (fun ω => dot (v ω) (P (τ ω))) μ) :
    (∫ s, dot (d s) (∫ ω, (if s < τ ω then v ω else 0) ∂μ) ∂ν) =
      ∫ ω, dot (v ω) (P (τ ω)) ∂μ := by
  classical
  rw [tail_work_fubini τ d v hv' hd hprod]
  simp_rw [hP, dot_sub]
  have hi : Integrable (fun ω => dot (v ω) p₀) μ := by
    simpa only [dot_comm (v _), dot_eq_re] using (hv.const_mul (star p₀)).re
  have hz : (∫ ω, dot (v ω) p₀ ∂μ) = 0 := by
    simp_rw [dot_comm (v _)]
    rw [← dot_integral_right _ _ hv, hb, dot_zero]
  rw [integral_sub hwork hi, hz, sub_zero]

/-- A calibration with unit speed and a constant active cost has equal
    total length and weighted cost. -/
theorem calibrated_mass_length {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {ν : Measure S} {μ : Measure Ω} (d Q : S → ℂ) (phi : Ω → ℝ) (R : ℝ)
    (hwork : (∫ ω, phi ω ∂μ) = ∫ s, dot (d s) (Q s) ∂ν)
    (hphi : ∀ᵐ ω ∂μ, phi ω = R)
    (hQ : ∀ᵐ s ∂ν, Q s = d s)
    (hd : ∀ᵐ s ∂ν, ‖d s‖ = 1) :
    ν.real Set.univ = R * μ.real Set.univ := by
  have hl : (∫ s, dot (d s) (Q s) ∂ν) = ν.real Set.univ := by
    calc
      _ = ∫ _, (1 : ℝ) ∂ν := integral_congr_ae (by
        filter_upwards [hQ, hd] with s hq hs
        rw [hq, dot_self, hs]
        norm_num)
      _ = _ := by simp
  rw [integral_congr_ae hphi, integral_const, hl] at hwork
  simpa [smul_eq_mul, mul_comm] using hwork.symm
end Bellman.Calibration

