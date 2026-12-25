import Bellman.Triangle.TimeMeasure

open Set MeasureTheory Bellman.SO2 Bellman.Calibration
noncomputable section
namespace Bellman.General

/-- Integrability of the vector tail itself, independently of velocity. -/
theorem timeLoad_integrable {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsFiniteMeasure π] {τ : Ω → ℝ} {v : Ω → ℂ}
    (ht : Measurable τ) (hv : Measurable v) {V : ℝ} (hb : ∀ w, ‖v w‖ ≤ V)
    {L : ℝ} (hr : ∀ w, τ w ∈ Icc 0 L) :
    Integrable (fun s => timeLoad π τ v (Ioc s L)) (volume.restrict (Ioc 0 L)) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 L)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hi : Integrable v π := Integrable.mono' (integrable_const _) hv.aestronglyMeasurable
    (Filter.Eventually.of_forall hb)
  let g := fun p : ℝ × Ω => if p.1 < τ p.2 then v p.2 else 0
  have mg : Measurable g := Measurable.ite (measurableSet_lt measurable_fst (ht.comp measurable_snd))
    (hv.comp measurable_snd) measurable_const
  have ig : Integrable g (ν.prod π) := by
    apply Integrable.mono' (integrable_const V) mg.aestronglyMeasurable
    filter_upwards [] with p
    unfold g
    split_ifs
    · exact hb p.2
    · simpa using (norm_nonneg _).trans (hb p.2)
  simp_rw [(timeLoad_tail ht hi hr _).1]
  exact ig.integral_prod_left

namespace Forest

/-- A calibrated candidate needs a separate all-directions test.
The resulting curve has the same image and exact length, including L=0.
Scaling space by 1/R gives the normalized mass and support threshold. -/
theorem arc_candidate_upper (T : Forest) (P : ℝ → ℂ) (hc : Continuous P)
    {L : ℝ} (hL : 0 ≤ L) (len : eVariationOn P (Icc 0 L) = ENNReal.ofReal L)
    (test : T.R ≤ T.m (P '' Icc 0 L)) :
    T.E ≤ L ∧ ∃ γ : Curve, range γ = P '' Icc 0 L ∧ Rectifiable γ ∧
      T.escapes (range γ) ∧ (length γ).toReal = L ∧
      (length (scale T.R⁻¹ γ)).toReal = L / T.R ∧
      1 ≤ T.m (range (scale T.R⁻¹ γ)) := by
  let t := fun x : unitInterval => L * (x:ℝ)
  have ht : Continuous t := by unfold t; fun_prop
  have mt : Monotone t := fun _ _ h => mul_le_mul_of_nonneg_left h hL
  have r : range t = Icc 0 L := by
    apply Subset.antisymm
    · rintro _ ⟨u,rfl⟩
      exact ⟨mul_nonneg hL u.property.1,mul_le_of_le_one_right hL u.property.2⟩
    · have h := isPreconnected_univ.intermediate_value
        (mem_univ (0 : unitInterval)) (mem_univ (1 : unitInterval)) ht.continuousOn
      simpa [t] using h
  let γ : Curve := ⟨P ∘ t,hc.comp ht⟩
  have image : range γ = P '' Icc 0 L := by rw [← r,← range_comp]; rfl
  have l : length γ = ENNReal.ofReal L := by
    change eVariationOn (P ∘ t) univ = _
    rw [eVariationOn.comp_eq_of_monotoneOn P t (mt.monotoneOn univ),image_univ,r,len]
  have rect : Rectifiable γ := by rw [Rectifiable,l]; exact ENNReal.ofReal_ne_top
  have esc : T.escapes (range γ) := (T.criterion (isCompact_range γ.continuous)
    (range_nonempty _)).mpr (image.symm ▸ test)
  have eq : (length γ).toReal = L := by rw [l,ENNReal.toReal_ofReal hL]
  refine ⟨csInf_le T.bounded ⟨γ,rect,esc,eq⟩,γ,image,rect,esc,eq,?_,?_⟩
  · rw [scale_length γ (inv_pos.mpr T.pos),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_pos.mpr T.pos).le,eq,div_eq_mul_inv,mul_comm]
  · rw [T.scale_score γ (inv_pos.mpr T.pos).le,image]
    exact (inv_mul_cancel₀ T.pos.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left test (inv_pos.mpr T.pos).le)

/-- The sharpness implication for the actual vector measure, with an
arbitrary constant support level (including normalized level one). -/
theorem joint_work_length (T : Forest) (μ : Measure ℂ) [IsFiniteMeasure μ]
    (P : ℝ → ℂ) (hl : LipschitzWith 1 P) {L : ℝ} (hL : 0 ≤ L)
    (len : eVariationOn P (Icc 0 L) = ENNReal.ofReal L)
    (W : VectorMeasure ℝ ℂ) {R : ℝ}
    (work : (∫ r, T.phi (P '' Icc 0 L) r ∂μ) =
      ∫ s in Ioc 0 L, dot (W (Ioc s L)) (deriv P s))
    (tight : ∀ᵐ r ∂μ, T.phi (P '' Icc 0 L) r = R)
    (sharp : ∀ᵐ s ∂(volume.restrict (Ioc 0 L)), W (Ioc s L) = deriv P s) :
    L = R * μ.real univ := by
  simp_rw [dot_comm _ (deriv P _)] at work
  have k := calibrated_mass_length (deriv P) (fun s => W (Ioc s L)) _ R work tight
    sharp (arc_speed P hl hL len)
  simpa [Measure.real,Real.volume_Ioc,hL] using k

end Forest
end Bellman.General

