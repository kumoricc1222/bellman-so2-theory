import Bellman.Calibration.FTC
import Bellman.Triangle.Speed
import Bellman.Calibration.TailIntegrability
open MeasureTheory Set Bellman.Calibration Bellman.SO2
open scoped ENNReal
noncomputable section
namespace Bellman.General

theorem arc_speed (P : ℝ → ℂ) (hl : LipschitzWith 1 P)
    {L : ℝ} (hL : 0 ≤ L) (len : eVariationOn P (Icc 0 L) = ENNReal.ofReal L) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 L)), ‖deriv P t‖ = 1 :=
  speed_of_length P hl (fun _ _ h => lipschitz_displacement P hl h) hL len

theorem primitive_tail (P : ℝ → ℂ) (hl : LipschitzWith 1 P)
    {L t : ℝ} (ht : t ∈ Icc 0 L) :
    (∫ s in Ioc 0 L, if s < t then deriv P s else 0) = P t - P 0 := by
  have eq : (fun s => if s < t then deriv P s else 0) = (Iio t).indicator (deriv P) := by
    ext s; simp [Set.indicator]
  have h : Iio t ∩ Ioc 0 L = Ioo 0 t := by
    ext s
    exact ⟨fun e => ⟨e.2.1,e.1⟩,fun e => ⟨e.2,e.1,e.2.le.trans ht.2⟩⟩
  rw [eq,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    h,Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le ht.1]
  exact lipschitz_displacement P hl ht.1

theorem arc_work {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (P : ℝ → ℂ) (hl : LipschitzWith 1 P) {L : ℝ}
    (τ : Ω → ℝ) (v : Ω → ℂ) (hτ : Measurable τ) (ht : ∀ ω, τ ω ∈ Icc 0 L)
    (hv : Measurable v) (V : ℝ) (hb : ∀ ω, ‖v ω‖ ≤ V) (bal : (∫ ω, v ω ∂μ) = 0) :
    (∫ s in Ioc 0 L, dot (deriv P s) (∫ ω, (if s < τ ω then v ω else 0) ∂μ)) =
      ∫ ω, dot (v ω) (P (τ ω)) ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 L)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have vel (s : ℝ) : ‖deriv P s‖ ≤ 1 := by simpa using norm_deriv_le_of_lipschitz hl (x₀ := s)
  obtain ⟨a,b,c⟩ := tail_integrability (μ := μ) (ν := ν) τ (deriv P) v hτ
    (measurable_deriv P) hv 1 V vel hb
  have hi : Integrable v μ := memLp_one_iff_integrable.mp
    (MemLp.of_bound hv.aestronglyMeasurable V (Filter.Eventually.of_forall hb))
  apply tail_path_work (ν := ν) τ (deriv P) v P (P 0) hi bal a b c
    (fun ω => primitive_tail P hl (ht ω))
  have hp : Measurable (fun ω => P (τ ω)) := hl.continuous.measurable.comp hτ
  have hm : Measurable (fun ω => dot (v ω) (P (τ ω))) := by
    have aux {f g : Ω → ℂ} (hf : Measurable f) (hg : Measurable g) :
        Measurable (fun x => dot (f x) (g x)) := by
      unfold dot
      fun_prop
    exact aux hv hp
  apply Integrable.mono' (integrable_const (V*(L+‖P 0‖))) hm.aestronglyMeasurable
  filter_upwards [] with ω
  have k := hl.dist_le_mul (τ ω) 0
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (ht ω).1,NNReal.coe_one,one_mul] at k
  have d := norm_sub_norm_le (P (τ ω)) (P 0)
  rw [dist_eq_norm] at k
  have bound : ‖P (τ ω)‖ ≤ L + ‖P 0‖ := by linarith [(ht ω).2]
  rw [Real.norm_eq_abs]
  exact (abs_dot_le _ _).trans (mul_le_mul (hb ω) bound (norm_nonneg _) ((norm_nonneg _).trans (hb ω)))
end Bellman.General
