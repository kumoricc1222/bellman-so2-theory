import Bellman.Triangle.AtomTail

open Set Filter MeasureTheory Topology
open scoped ENNReal
noncomputable section
namespace Bellman.General

/-- Outside a finite set of protected atoms, every sufficiently small window
has small mass. The two contributions are the nonatomic part and the atomic
tail. The centers may range over any compact set. -/
theorem protected_windows {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hk : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset ℂ, (↑F : Set ℂ) ⊆ atoms μ ∧ ∃ δ > 0,
      ∀ q ∈ K, μ.real (Metric.ball q δ \ (↑F : Set ℂ)) < ε := by
  classical
  obtain ⟨F,hF,hsmall⟩ := finite_atomic_tail μ
    (show 0 < ENNReal.ofReal (ε/2) from ENNReal.ofReal_pos.mpr (by linarith))
  let ν := μ.restrict (atoms μ)ᶜ
  haveI : NoAtoms ν := ⟨fun x => nonatomic_remainder μ x⟩
  obtain ⟨δ,hδ,hd⟩ := small_windows (μ := ν) hk
    (show 0 < ENNReal.ofReal (ε/2) from ENNReal.ofReal_pos.mpr (by linarith))
  refine ⟨F,hF,δ,hδ,?_⟩
  intro q hq
  have hb := hd q hq (Metric.ball q δ) Subset.rfl
  rw [show ν (Metric.ball q δ) = μ (Metric.ball q δ ∩ (atoms μ)ᶜ) from
    Measure.restrict_apply Metric.isOpen_ball.measurableSet] at hb
  have hsub : Metric.ball q δ \ (↑F : Set ℂ) ⊆
      (Metric.ball q δ ∩ (atoms μ)ᶜ) ∪ (atoms μ \ (↑F : Set ℂ)) := by
    intro x hx
    by_cases h : x ∈ atoms μ
    · exact Or.inr ⟨h,hx.2⟩
    · exact Or.inl ⟨hx.1,h⟩
  have hm := (measure_mono (μ := μ) hsub).trans (measure_union_le (μ := μ) _ _)
  have hh : μ (Metric.ball q δ \ (↑F : Set ℂ)) < ENNReal.ofReal ε := by
    apply hm.trans_lt
    calc
      _ < ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) :=
        ENNReal.add_lt_add hb hsmall
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  exact (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hh |>.trans_eq
    (ENNReal.toReal_ofReal he.le)

/-- Arbitrary two endpoint cuts can differ only in their exceptional
windows. The protected atoms must agree on the two sides of the comparison. -/
theorem two_window_cut_error {μ : Measure ℂ} [IsFiniteMeasure μ]
    {f : ℂ → ℂ} (hf : Integrable f μ) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ R) {K : Set ℂ} (hk : IsCompact K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset ℂ, (↑F : Set ℂ) ⊆ atoms μ ∧ ∃ δ > 0,
      ∀ x ∈ K, ∀ y ∈ K, ∀ A B : Set ℂ, MeasurableSet A → MeasurableSet B →
      (∀ z, z ∉ ((Metric.ball x δ \ (↑F : Set ℂ)) ∪
        (Metric.ball y δ \ (↑F : Set ℂ))) → (z ∈ A ↔ z ∈ B)) →
      ‖(∫ z in A, f z ∂μ) - ∫ z in B, f z ∂μ‖ ≤ 2*R*ε := by
  classical
  obtain ⟨F,hF,δ,hδ,hd⟩ := protected_windows (μ := μ) hk he
  refine ⟨F,hF,δ,hδ,?_⟩
  intro x hx y hy A B ha hb' ho
  have hw (z : ℂ) : MeasurableSet (Metric.ball z δ \ (↑F : Set ℂ)) :=
    Metric.isOpen_ball.measurableSet.diff F.measurableSet
  have h := cut_error f hf hb ha hb' ((hw x).union (hw y)) ho
  have hu := measureReal_union_le (μ := μ)
    (Metric.ball x δ \ (↑F : Set ℂ)) (Metric.ball y δ \ (↑F : Set ℂ))
  calc
    _ ≤ R * μ.real ((Metric.ball x δ \ (↑F : Set ℂ)) ∪
      (Metric.ball y δ \ (↑F : Set ℂ))) := h
    _ ≤ R * (μ.real (Metric.ball x δ \ (↑F : Set ℂ)) +
      μ.real (Metric.ball y δ \ (↑F : Set ℂ))) := mul_le_mul_of_nonneg_left hu hR
    _ ≤ 2*R*ε := by nlinarith [hd x hx, hd y hy]

end Bellman.General
