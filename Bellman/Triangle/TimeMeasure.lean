import Bellman.Triangle.JointLaw
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

open Set MeasureTheory Bellman.SO2 Bellman.Calibration
noncomputable section
namespace Bellman.General

variable {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} {τ : Ω → ℝ} {v : Ω → ℂ}

/-- The pushforward is a countably additive vector measure, even when a
direction atom is split over several times in the joint law. -/
def timeLoad (π : Measure Ω) (τ : Ω → ℝ) (v : Ω → ℂ) : VectorMeasure ℝ ℂ :=
  (π.withDensityᵥ v).map τ

theorem timeLoad_apply (ht : Measurable τ) (hv : Integrable v π)
    {B : Set ℝ} (hB : MeasurableSet B) :
    timeLoad π τ v B = ∫ w in τ ⁻¹' B, v w ∂π := by
  rw [timeLoad,VectorMeasure.map_apply _ ht hB,withDensityᵥ_apply hv (ht hB)]

theorem timeLoad_balance (ht : Measurable τ) (hv : Integrable v π)
    {L : ℝ} (hr : ∀ w, τ w ∈ Icc 0 L) (bal : (∫ w, v w ∂π) = 0) :
    timeLoad π τ v (Icc 0 L) = 0 := by
  rw [timeLoad_apply ht hv measurableSet_Icc,eq_univ_of_forall
    (show ∀ w, w ∈ τ ⁻¹' Icc 0 L from hr),setIntegral_univ,bal]

theorem timeLoad_tail (ht : Measurable τ) (hv : Integrable v π)
    {L : ℝ} (hr : ∀ w, τ w ∈ Icc 0 L) (s : ℝ) :
    timeLoad π τ v (Ioc s L) = (∫ w, if s < τ w then v w else 0 ∂π) ∧
    timeLoad π τ v (Icc s L) = (∫ w, if s ≤ τ w then v w else 0 ∂π) := by
  constructor
  · rw [timeLoad_apply ht hv measurableSet_Ioc,← integral_indicator (ht measurableSet_Ioc)]
    apply integral_congr_ae
    filter_upwards [] with w
    simp [Set.indicator,(hr w).2]
  · rw [timeLoad_apply ht hv measurableSet_Icc,← integral_indicator (ht measurableSet_Icc)]
    apply integral_congr_ae
    filter_upwards [] with w
    simp [Set.indicator,(hr w).2]

theorem timeLoad_tails_ae [IsFiniteMeasure π] (ht : Measurable τ) (hv : Integrable v π)
    {L : ℝ} (hr : ∀ w, τ w ∈ Icc 0 L) :
    ∀ᵐ s ∂(volume : Measure ℝ), timeLoad π τ v (Ioc s L) = timeLoad π τ v (Icc s L) := by
  simp_rw [(timeLoad_tail ht hv hr _).1,(timeLoad_tail ht hv hr _).2]
  exact ae_iff.mpr ((tail_endpoints π τ ht v).measure_zero _)

/-- Uniform over all finite disjoint Borel families, without assuming a
partition or that the intervals lie within the path's time domain. -/
theorem timeLoad_variation (ht : Measurable τ) (hv : Integrable v π)
    {ι : Type*} [Fintype ι] (B : ι → Set ℝ) (hb : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (Function.onFun Disjoint B)) :
    ∑ i, ‖timeLoad π τ v (B i)‖ ≤ ∫ w, ‖v w‖ ∂π := by
  calc
    _ ≤ ∑ i, ∫ w in τ ⁻¹' B i, ‖v w‖ ∂π := by
      apply Finset.sum_le_sum
      intro i _
      rw [timeLoad_apply ht hv (hb i)]
      exact norm_integral_le_integral_norm _
    _ = ∫ w in ⋃ i, τ ⁻¹' B i, ‖v w‖ ∂π :=
      (integral_fintype_iUnion (s := fun i => τ ⁻¹' B i) (fun i => ht (hb i))
        (fun i j h => (hd h).preimage _) (fun _ => hv.norm.integrableOn)).symm
    _ ≤ _ := setIntegral_le_integral hv.norm (Filter.Eventually.of_forall (fun _ => norm_nonneg _))

namespace Forest

theorem source_time_data (T : Forest) [IsFiniteMeasure π]
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hu : ∀ᵐ r ∂μ, ‖r‖ = 1)
    (q : Ω → ℂ) (j : Ω → Fin 3) (unit : ∀ ω, ‖q ω‖ = 1)
    (hm : Measurable (fun w => (q w,j w)))
    (law : π.map (fun w => (q w,j w)) = μ.prod Measure.count) :
    let g := fun w => T.source (q w) (j w)
    Measurable g ∧ Integrable g π ∧ (∀ w, ‖g w‖ ≤ T.perimeter) ∧
    (∫ w, g w ∂π) = 0 ∧ (∫ w, ‖g w‖ ∂π) = T.perimeter * μ.real univ := by
  let g := fun w => T.source (q w) (j w)
  have c : ∀ i, Continuous (fun r => T.source r i) := by
    intro i
    fin_cases i <;> simp [source] <;> fun_prop
  have hv : Measurable g :=
    (show Continuous (Function.uncurry T.source) from
      continuous_prod_of_discrete_right.mpr c).measurable.comp hm
  have bd : ∀ ω, ‖g ω‖ ≤ T.perimeter := by
    intro ω
    unfold g perimeter
    generalize j ω = i
    fin_cases i <;> simp [source,norm_mul,unit] <;>
      linarith [norm_nonneg T.u,norm_nonneg T.v,norm_nonneg T.w]
  refine ⟨hv,Integrable.mono' (integrable_const _) hv.aestronglyMeasurable
    (Filter.Eventually.of_forall bd),bd,?_,?_⟩
  · rw [source_law π μ hu q j hm law T.source c]
    simp [T.sum_source]
  · rw [source_law π μ hu q j hm law (fun r i => ‖T.source r i‖) (fun i => (c i).norm)]
    calc
      _ = ∫ _ : ℂ, T.perimeter ∂μ := by
        apply integral_congr_ae
        filter_upwards [hu] with r hr
        simp [source,Fin.sum_univ_succ,norm_mul,hr,perimeter,add_assoc]
      _ = _ := by rw [integral_const,smul_eq_mul,mul_comm]

/-- Equation (3.9) for every legal joint distribution. No sharpness,
escape, prior tail bound, or speed saturation is required. -/
theorem joint_work (T : Forest) [IsFiniteMeasure π]
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hu : ∀ᵐ r ∂μ, ‖r‖ = 1)
    (P : ℝ → ℂ) (hl : LipschitzWith 1 P) {L : ℝ} (hL : 0 ≤ L)
    (hτ : Measurable τ) (ht : ∀ ω, τ ω ∈ Icc 0 L)
    (q : Ω → ℂ) (j : Ω → Fin 3) (unit : ∀ ω, ‖q ω‖ = 1)
    (hm : Measurable (fun w => (q w,j w)))
    (law : π.map (fun w => (q w,j w)) = μ.prod Measure.count)
    (contact : ∀ᵐ ω ∂π, dot (T.source (q ω) (j ω)) (P (τ ω)) =
      support (P '' Icc 0 L) (T.source (q ω) (j ω))) :
    let g := fun w => T.source (q w) (j w)
    let W := timeLoad π τ g
    W (Icc 0 L) = 0 ∧
    (∀ s, W (Ioc s L) = ∫ w, if s < τ w then g w else 0 ∂π) ∧
    (∀ (n : ℕ) (B : Fin n → Set ℝ), (∀ i, MeasurableSet (B i)) →
      Pairwise (Function.onFun Disjoint B) → ∑ i, ‖W (B i)‖ ≤ T.perimeter * μ.real univ) ∧
    (∫ r, T.phi (P '' Icc 0 L) r ∂μ) =
      ∫ s in Ioc 0 L, dot (W (Ioc s L)) (deriv P s) := by
  obtain ⟨hv,hi,bd,bal,eq⟩ := T.source_time_data μ hu q j unit hm law
  refine ⟨timeLoad_balance hτ hi ht bal,fun s => (timeLoad_tail hτ hi ht s).1,
    fun _ B hb hd => (timeLoad_variation hτ hi B hb hd).trans_eq eq,?_⟩
  have k : IsCompact (P '' Icc 0 L) := isCompact_Icc.image hl.continuous
  have e := (nonempty_Icc.mpr hL).image P
  have c : ∀ i, Continuous (fun r => T.source r i) := by
    intro i
    fin_cases i <;> simp [source] <;> fun_prop
  simp_rw [(timeLoad_tail hτ hi ht _).1,dot_comm _ (deriv P _)]
  rw [arc_work P hl τ _ hτ ht hv _ bd bal,integral_congr_ae contact]
  rw [source_law π μ hu q j hm law (fun r i => support (P '' Icc 0 L) (T.source r i))
    (fun i => (support_cont k e).comp (c i))]
  simp_rw [T.sum_support]

end Forest
end Bellman.General

