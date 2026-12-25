import Bellman.Calibration.Velocity
import Bellman.SO2.Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.ENNReal.BigOperators
open MeasureTheory Set
open scoped ENNReal
namespace Bellman.General

theorem speed_of_length (P : ℝ → ℂ) (hl : LipschitzWith 1 P)
    (disp : ∀ a b : ℝ, a ≤ b → (∫ t in a..b, deriv P t) = P b - P a)
    {L : ℝ} (hL : 0 ≤ L) (len : eVariationOn P (Icc 0 L) = ENNReal.ofReal L) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 L)), ‖deriv P t‖ = 1 := by
  let f := fun t => ‖deriv P t‖
  have hi (a b : ℝ) : IntegrableOn f (Ioc a b) volume := by
    haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc a b)) := ⟨by simp⟩
    apply Integrable.mono' (integrable_const (1:ℝ))
    · exact (measurable_deriv P).norm.aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae (Bellman.Calibration.velocity_exists_le P hl)] with t ht
    simpa [f] using ht.2
  have int (a b : ℝ) : IntervalIntegrable f volume a b := ⟨hi a b,hi b a⟩
  have pos : 0 ≤ᵐ[volume.restrict (Ioc 0 L)] f := Filter.Eventually.of_forall (fun _ => norm_nonneg _)
  have bound : eVariationOn P (Icc 0 L) ≤ ENNReal.ofReal (∫ t in (0:ℝ)..L, f t) := by
    apply iSup_le
    rintro ⟨n,t,ht,hm⟩
    simp only [edist_dist,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ i ∈ Finset.range n, ∫ s in t i..t (i+1), f s := by
        apply Finset.sum_le_sum
        intro i _
        have le := ht (Nat.le_succ i)
        rw [dist_eq_norm,← disp _ _ le]
        exact intervalIntegral.norm_integral_le_integral_norm le
      _ = ∫ s in (t 0)..(t n), f s :=
        intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => int _ _)
      _ ≤ _ := intervalIntegral.integral_mono_interval (hm 0).1 (ht (Nat.zero_le _))
        (hm n).2 pos (int _ _)
  rw [len,intervalIntegral.integral_of_le hL] at bound
  have hb : f ≤ᵐ[volume.restrict (Ioc 0 L)] (fun _ => (1:ℝ)) := by
    filter_upwards [ae_restrict_of_ae (Bellman.Calibration.velocity_exists_le P hl)] with t ht
    exact ht.2
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 L)) := ⟨by simp⟩
  apply (integral_eq_iff_of_ae_le (hi 0 L) (integrable_const 1) hb).mp
  apply le_antisymm (integral_mono_ae (hi 0 L) (integrable_const 1) hb)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
  rw [ENNReal.toReal_ofReal hL,ENNReal.toReal_ofReal (integral_nonneg_of_ae pos)] at h
  simpa [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal hL] using h

end Bellman.General
