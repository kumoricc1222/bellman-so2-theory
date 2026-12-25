import Bellman.Calibration.Approximation
import Bellman.Triangle.Certified
import Mathlib.MeasureTheory.Measure.Regular
open MeasureTheory Set Bellman.SO2 Bellman.Calibration
open scoped ENNReal
noncomputable section
namespace Bellman.General

theorem small_windows {μ : Measure ℂ} [IsFiniteMeasure μ] [NoAtoms μ]
    {K : Set ℂ} (h : IsCompact K) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ K, ∀ S ⊆ Metric.ball q δ, μ S < ε := by
  have a (q : ℂ) : ∃ U : Set ℂ, U ⊇ {q} ∧ IsOpen U ∧ μ U < ε :=
    Set.exists_isOpen_lt_of_lt _ _ (by simpa using he : μ {q} < ε)
  choose U hu ho hb using a
  have s : K ⊆ ⋃ q, U q := fun q _ => mem_iUnion.mpr ⟨q,hu q (mem_singleton q)⟩
  obtain ⟨δ,hδ,b⟩ := lebesgue_number_lemma_of_metric h ho s
  refine ⟨δ,hδ,?_⟩
  intro q hq S hs
  obtain ⟨x,hx⟩ := b q hq
  exact (measure_mono (hs.trans hx)).trans_lt (hb x)

theorem cut_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : Ω → ℂ) (hf : Integrable f μ) {R : ℝ} (b : ∀ᵐ q ∂μ, ‖f q‖ ≤ R)
    {A B W : Set Ω} (a : MeasurableSet A) (c : MeasurableSet B)
    (hw : MeasurableSet W) (out : ∀ q, q ∉ W → (q ∈ A ↔ q ∈ B)) :
    ‖(∫ q in A, f q ∂μ) - ∫ q in B, f q ∂μ‖ ≤ R * μ.real W := by
  have h : Integrable (fun q => A.indicator f q - B.indicator f q) μ :=
    (hf.indicator a).sub (hf.indicator c)
  have eq : W.indicator (fun q => A.indicator f q - B.indicator f q) =
      (fun q => A.indicator f q - B.indicator f q) := by
    funext q
    by_cases e : q ∈ W
    · simp [e]
    · by_cases u : q ∈ A
      · simp [e,u,(out q e).mp u]
      · simp [e,u,mt (out q e).mpr u]
  rw [← integral_indicator a,← integral_indicator c,
    ← integral_sub (hf.indicator a) (hf.indicator c),← eq,integral_indicator hw]
  have mu : (μ.restrict W).real univ = μ.real W := by simp [Measure.real]
  rw [← mu]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ae_restrict_of_ae b] with q hq
  have p := (norm_nonneg _).trans hq
  by_cases u : q ∈ A <;> by_cases v : q ∈ B <;> simp [u,v,hq,p]

namespace Forest
variable (T : Forest)

theorem joint_error {ι : Type*} [Fintype ι] (a : Fin 3 → ι → ℝ)
    (hn : ∀ j i, 0 ≤ a j i) (hs : ∀ j, ∑ i, a j i = 1)
    {q r : ℂ} {δ : ℝ} (hd : ‖q-r‖ ≤ δ) :
    ∑ i, ‖assigned (T.source q) a i - assigned (T.source r) a i‖ ≤ T.perimeter*δ := by
  classical
  calc
    _ ≤ ∑ i, ∑ j, a j i * ‖T.source q j - T.source r j‖ := by
      apply Finset.sum_le_sum
      intro i _
      unfold assigned
      rw [← Finset.sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum fun j _ => by rw [← smul_sub,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (hn j i)]
    _ = ∑ j, ‖T.source q j - T.source r j‖ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,hs,one_mul]
    _ ≤ _ := by
      simp only [source,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
        Matrix.cons_val_succ,add_zero,perimeter]
      linarith only [rotated_source_error q r T.u hd,rotated_source_error q r T.v hd,
        rotated_source_error q r T.w hd]

theorem mesh_prefix {ι : Type*} [Fintype ι] {μ : Measure ℂ} [IsFiniteMeasure μ]
    (a : ℂ → Fin 3 → ι → ℝ) (r : ℂ → ℂ)
    (hn : ∀ q j i, 0 ≤ a q j i) (hs : ∀ q j, ∑ i, a q j i = 1)
    (hi : ∀ i, Integrable (fun q => assigned (T.source q) (a q) i) μ)
    (hr : ∀ i, Integrable (fun q => assigned (T.source (r q)) (a q) i) μ)
    {δ : ℝ} (hd : ∀ᵐ q ∂μ, ‖q-r q‖ ≤ δ) (s : Finset ι) :
    ‖(∑ i ∈ s, ∫ q, assigned (T.source q) (a q) i ∂μ) -
      ∑ i ∈ s, ∫ q, assigned (T.source (r q)) (a q) i ∂μ‖ ≤
      T.perimeter*μ.real univ*δ := by
  rw [← integral_finset_sum _ (fun i _ => hi i),← integral_finset_sum _ (fun i _ => hr i),
    mul_right_comm]
  apply integral_error_le _ _ (integrable_finset_sum _ (fun i _ => hi i))
    (integrable_finset_sum _ (fun i _ => hr i))
  filter_upwards [hd] with q hq
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ s) (fun _ _ _ => norm_nonneg _)).trans
      (T.joint_error (a q) (hn q) (hs q) hq))
end Forest
end Bellman.General
