import Bellman.Triangle.CircleCuts

open Set MeasureTheory Bellman.SO2 Bellman.Calibration
noncomputable section
namespace Bellman.General

/-- The same protected atoms and threshold work for every source vector
w, both endpoints, and every open/closed endpoint convention. -/
theorem moving_circle_cuts {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hu : ∀ᵐ z ∂μ, ‖z‖ = 1) {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset ℂ, (↑F : Set ℂ) ⊆ atoms μ ∧ ∃ d > 0,
      ∀ δ : ℝ, 0 < δ → δ ≤ d →
      ∀ g : ℂ → ℂ, Measurable g → EqOn g id (↑F : Set ℂ) →
        (∀ q, ‖q‖ = 1 → ‖g q‖ = 1 ∧ ‖q-g q‖ < δ) →
      ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ∀ f : ℂ → ℝ, Continuous f →
        (∀ z, ‖z‖ = 1 → f z = 0 → z = x ∨ z = y) →
      ∀ A : Set ℂ, MeasurableSet A →
        (∀ z, ‖z‖ = 1 → (0 < f z → z ∈ A) ∧ (z ∈ A → 0 ≤ f z)) →
      ∀ w : ℂ, ‖(∫ z in A, z*w ∂μ) - ∫ z in g ⁻¹' A, g z*w ∂μ‖ ≤
        2*‖w‖*ε + ‖w‖*μ.real univ*δ := by
  have hi : Integrable (fun z : ℂ => z) μ :=
    Integrable.mono' (integrable_const 1) measurable_id.aestronglyMeasurable
      (hu.mono (fun _ h => h.le))
  obtain ⟨F,hF,d,hd,err⟩ := uniform_circle_cuts hi zero_le_one
    (hu.mono fun _ h => h.le) he
  refine ⟨F,hF,d,hd,?_⟩
  intro δ hδ hδd g hg fix near x y hx hy f hf ends A hA side w
  have e := err g hg fix (fun q h => ⟨(near q h).1,(near q h).2.trans_le hδd⟩)
    x y hx hy f hf ends A hA side
  have eq (B : Set ℂ) : ({z : ℂ | ‖z‖ = 1} ∩ B : Set ℂ) =ᵐ[μ] B := by
    filter_upwards [hu] with z h
    exact propext (and_iff_right h)
  rw [setIntegral_congr_set (eq A),setIntegral_congr_set (eq (g ⁻¹' A))] at e
  have gi : Integrable g μ :=
    Integrable.mono' (integrable_const 1) hg.aestronglyMeasurable
      (hu.mono fun z h => (near z h).1.le)
  have move := integral_error_le (μ := μ.restrict (g ⁻¹' A)) (fun z => z) g
    hi.restrict gi.restrict (δ := δ) (ae_restrict_of_ae (hu.mono fun z h => (near z h).2.le))
  have mass : (μ.restrict (g ⁻¹' A)).real univ ≤ μ.real univ := by
    rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact measureReal_mono (subset_univ _)
  rw [integral_mul_const,integral_mul_const,← sub_mul,norm_mul]
  calc
    _ ≤ (2*1*ε + δ*μ.real univ)*‖w‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (norm_sub_le_norm_sub_add_norm_sub _ (∫ z in g ⁻¹' A, z ∂μ) _).trans
      exact add_le_add e (move.trans (mul_le_mul_of_nonneg_left mass hδ.le))
    _ = _ := by ring

/-- The two truncated pieces in a boundary cell may differ, and may
even have different masses. This estimate costs twice the cell mass. -/
theorem crossing_cell {μ : Measure ℂ} [IsFiniteMeasure μ]
    {I A B : Set ℂ} (ha : A ⊆ I) (hb : B ⊆ I) {v v' : ℂ → ℂ}
    {R : ℝ} (hr : 0 ≤ R) (h : ∀ᵐ q ∂μ, ‖v q‖ ≤ R) (h' : ∀ᵐ q ∂μ, ‖v' q‖ ≤ R) :
    ‖(∫ q in A, v q ∂μ) - ∫ q in B, v' q ∂μ‖ ≤ 2*R*μ.real I := by
  have bd {S : Set ℂ} (hs : S ⊆ I) {g : ℂ → ℂ} (hg : ∀ᵐ q ∂μ, ‖g q‖ ≤ R) :
      ‖∫ q in S, g q ∂μ‖ ≤ R*μ.real I := by
    apply (norm_integral_le_of_norm_le_const (ae_restrict_of_ae hg)).trans
    rw [show (μ.restrict S).real univ = μ.real S by simp [Measure.real]]
    exact mul_le_mul_of_nonneg_left (measureReal_mono hs) hr
  exact (norm_sub_le _ _).trans ((add_le_add (bd ha h) (bd hb h')).trans_eq (by ring))

/-- A fractional endpoint is the prescribed weighted average of its two
endpoint conventions. Repeating this operation treats both endpoints. -/
def splitCut (t : ℝ) (a b : ℂ) := (1-t) • a + t • b

theorem splitCut_error {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {a b a' b' : ℂ} {e : ℝ} (ha : ‖a-a'‖ ≤ e) (hb : ‖b-b'‖ ≤ e) :
    ‖splitCut t a b - splitCut t a' b'‖ ≤ e := by
  rw [show splitCut t a b - splitCut t a' b' =
    (1-t) • (a-a') + t • (b-b') by unfold splitCut; module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)).trans_eq (by ring)

theorem two_splitCut_error {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    {a b : Bool → Bool → ℂ} {e : ℝ} (h : ∀ i j, ‖a i j - b i j‖ ≤ e) :
    ‖splitCut s (splitCut t (a false false) (a false true)) (splitCut t (a true false) (a true true)) -
      splitCut s (splitCut t (b false false) (b false true)) (splitCut t (b true false) (b true true))‖ ≤ e :=
  splitCut_error hs (splitCut_error ht (h _ _) (h _ _)) (splitCut_error ht (h _ _) (h _ _))

end Bellman.General

