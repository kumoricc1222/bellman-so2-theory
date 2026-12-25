import Bellman.Triangle.JointEquality
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

open Set MeasureTheory ProbabilityTheory Bellman.SO2
noncomputable section
namespace Bellman.General

def unitRotation (q : ℂ) : ℂ := if ‖q‖ = 1 then q else 1

theorem unitRotation_unit (q : ℂ) : ‖unitRotation q‖ = 1 := by
  unfold unitRotation
  split_ifs with h
  · exact h
  · simp

theorem unitRotation_measurable : Measurable unitRotation := by
  unfold unitRotation
  exact Measurable.ite (measurableSet_eq_fun measurable_id.norm measurable_const)
    measurable_id measurable_const

theorem unitRotation_ae (μ : Measure ℂ) (hu : ∀ᵐ q ∂μ, ‖q‖ = 1) :
    unitRotation =ᵐ[μ] id := by
  filter_upwards [hu] with q h
  simp [unitRotation,h]

/-- A Markov kernel on the source space assigns a distribution of times to
 each rotation and side. The composition retains the original source marginal. -/
theorem contactPlan_marginal (μ : Measure ℂ) [IsFiniteMeasure μ]
    (κ : Kernel (ℂ × Fin 3) ℝ) [IsMarkovKernel κ]
    (hu : ∀ᵐ q ∂μ, ‖q‖ = 1) :
    let ν := μ.prod (Measure.count : Measure (Fin 3))
    let π := ν ⊗ₘ κ
    let z := fun w : (ℂ × Fin 3) × ℝ => (unitRotation w.1.1, w.1.2)
    (∀ w, ‖(z w).1‖ = 1) ∧ Measurable z ∧ π.map z = ν := by
  let ν := μ.prod (Measure.count : Measure (Fin 3))
  let π := ν ⊗ₘ κ
  have hν : ∀ᵐ z ∂ν, ‖z.1‖ = 1 := by
    apply (Measure.ae_prod_iff_ae_ae
      (isClosed_eq continuous_fst.norm continuous_const).measurableSet).mpr
    exact hu.mono fun q h => Filter.Eventually.of_forall fun _ => h
  have hπ : ∀ᵐ w ∂π, ‖w.1.1‖ = 1 := by
    have hf : π.map Prod.fst = ν := Measure.fst_compProd ν κ
    exact ae_of_ae_map measurable_fst.aemeasurable (hf.symm ▸ hν)
  have hz : Measurable (fun w : (ℂ × Fin 3) × ℝ => (unitRotation w.1.1,w.1.2)) :=
    (unitRotation_measurable.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)
  refine ⟨fun w => unitRotation_unit _,hz,?_⟩
  change π.map _ = ν
  calc
    _ = π.map Prod.fst := by
      apply Measure.map_congr
      filter_upwards [hπ] with w hw
      simp [unitRotation,hw]
    _ = ν := Measure.fst_compProd ν κ

/-- A time kernel supported on actual contacts gives the equality criterion
with the source marginal counted once per rotation and side. The time is
clamped outside the interval to obtain a pointwise interval-valued map. -/
theorem contactPlan_equality (T : Forest) (μ : Measure ℂ) [IsFiniteMeasure μ]
    (κ : Kernel (ℂ × Fin 3) ℝ) [IsMarkovKernel κ]
    (hu : ∀ᵐ q ∂μ, ‖q‖ = 1)
    (P : ℝ → ℂ) (hl : LipschitzWith 1 P) {L : ℝ} (hL : 0 ≤ L)
    (len : eVariationOn P (Icc 0 L) = ENNReal.ofReal L)
    (esc : T.escapes (P '' Icc 0 L))
    (contact : ∀ᵐ z ∂μ.prod (Measure.count : Measure (Fin 3)), ∀ᵐ t ∂κ z,
      t ∈ Icc 0 L ∧ dot (T.source z.1 z.2) (P t) =
        support (P '' Icc 0 L) (T.source z.1 z.2))
    (bound : ∀ᵐ s ∂(volume.restrict (Ioc 0 L)),
      ‖∫ w : (ℂ × Fin 3) × ℝ,
        (if s < w.2 then T.source w.1.1 w.1.2 else 0) ∂
        ((μ.prod (Measure.count : Measure (Fin 3))) ⊗ₘ κ)‖ ≤ 1) :
    L = T.R * μ.real univ ↔
      (∀ᵐ q ∂μ, T.phi (P '' Icc 0 L) q = T.R) ∧
      (∀ᵐ s ∂(volume.restrict (Ioc 0 L)),
        (∫ w : (ℂ × Fin 3) × ℝ,
          (if s < w.2 then T.source w.1.1 w.1.2 else 0) ∂
          ((μ.prod (Measure.count : Measure (Fin 3))) ⊗ₘ κ)) = deriv P s) := by
  let ν := μ.prod (Measure.count : Measure (Fin 3))
  let π := ν ⊗ₘ κ
  let q := fun w : (ℂ × Fin 3) × ℝ => unitRotation w.1.1
  let j := fun w : (ℂ × Fin 3) × ℝ => w.1.2
  let τ := fun w : (ℂ × Fin 3) × ℝ => max 0 (min L w.2)
  have hτ : Measurable τ := measurable_const.max (measurable_const.min measurable_snd)
  have ht (w) : τ w ∈ Icc 0 L := ⟨le_max_left _ _,max_le hL (min_le_left _ _)⟩
  obtain ⟨hq,hm,hmarg⟩ := contactPlan_marginal μ κ hu
  have hν : ∀ᵐ z ∂ν, ‖z.1‖ = 1 := by
    apply (Measure.ae_prod_iff_ae_ae
      (isClosed_eq continuous_fst.norm continuous_const).measurableSet).mpr
    exact hu.mono fun _ h => Filter.Eventually.of_forall fun _ => h
  have hf : π.map Prod.fst = ν := Measure.fst_compProd ν κ
  have hp : ∀ᵐ w ∂π, ‖w.1.1‖ = 1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hf.symm ▸ hν)
  have hs : MeasurableSet {w : (ℂ × Fin 3) × ℝ |
      w.2 ∈ Icc 0 L ∧ dot (T.source w.1.1 w.1.2) (P w.2) =
        support (P '' Icc 0 L) (T.source w.1.1 w.1.2)} := by
    have cs : Continuous (Function.uncurry T.source) := by
      apply continuous_prod_of_discrete_right.mpr
      intro i
      change Continuous (fun r => T.source r i)
      fin_cases i <;> simp [Forest.source] <;> fun_prop
    have k : IsCompact (P '' Icc 0 L) := isCompact_Icc.image hl.continuous
    have e : (P '' Icc 0 L).Nonempty := (nonempty_Icc.mpr hL).image P
    have cs' : Continuous (fun w : (ℂ × Fin 3) × ℝ => T.source w.1.1 w.1.2) :=
      cs.comp continuous_fst
    have cd : Continuous (fun w : (ℂ × Fin 3) × ℝ => dot (T.source w.1.1 w.1.2) (P w.2)) := by
      have cp : Continuous (fun w : (ℂ × Fin 3) × ℝ => P w.2) :=
        hl.continuous.comp continuous_snd
      exact ((Complex.continuous_re.comp cs').mul (Complex.continuous_re.comp cp)).add
        ((Complex.continuous_im.comp cs').mul (Complex.continuous_im.comp cp))
    exact (measurableSet_Icc.preimage measurable_snd).inter
      (isClosed_eq cd ((support_cont k e).comp cs')).measurableSet
  have hc : ∀ᵐ w ∂π, w.2 ∈ Icc 0 L ∧ dot (T.source w.1.1 w.1.2) (P w.2) =
      support (P '' Icc 0 L) (T.source w.1.1 w.1.2) :=
    Measure.ae_compProd_of_ae_ae hs contact
  have ha : ∀ᵐ w ∂π, τ w = w.2 ∧ q w = w.1.1 := by
    filter_upwards [hc,hp] with w hw hw'
    exact ⟨by simp [τ,min_eq_right hw.1.2,max_eq_right hw.1.1],by simp [q,unitRotation,hw']⟩
  have hc' : ∀ᵐ w ∂π, dot (T.source (q w) (j w)) (P (τ w)) =
      support (P '' Icc 0 L) (T.source (q w) (j w)) := by
    filter_upwards [hc,ha] with w hw hw'
    simpa [hw'.1,hw'.2,j] using hw.2
  have eqtail (s : ℝ) :
      (∫ w, (if s < τ w then T.source (q w) (j w) else 0) ∂π) =
      ∫ w : (ℂ × Fin 3) × ℝ, (if s < w.2 then T.source w.1.1 w.1.2 else 0) ∂π := by
    apply integral_congr_ae
    filter_upwards [ha] with w hw
    simp only [hw.1,hw.2,j]
  have hb' : ∀ᵐ s ∂(volume.restrict (Ioc 0 L)),
      ‖∫ w, (if s < τ w then T.source (q w) (j w) else 0) ∂π‖ ≤ 1 := by
    filter_upwards [bound] with s hs'
    rwa [eqtail]
  have heq := Forest.joint_equality T π μ hu P hl hL len esc τ hτ ht q j hq hm hmarg hc' hb'
  simpa only [eqtail] using heq

end Bellman.General



