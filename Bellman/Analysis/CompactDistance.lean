import Bellman.Analysis.TimedPolygon

open Set Bellman.SO2 Bellman.General
noncomputable section
namespace Bellman.Analysis

theorem compact_nearest {s t : Set ℂ} (hs : IsCompact s) (ht : IsCompact t)
    (es : s.Nonempty) (et : t.Nonempty) {ε : ℝ} (hd : Metric.hausdorffDist s t ≤ ε) :
    ∀ x ∈ s, ∃ y ∈ t, dist x y ≤ ε := by
  intro x hx
  obtain ⟨y,hy,h⟩ := ht.exists_infDist_eq_dist et x
  have fin := Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded es et hs.isBounded ht.isBounded
  exact ⟨y,hy,h ▸ (Metric.infDist_le_hausdorffDist_of_mem hx fin).trans hd⟩

theorem compact_perturbation (T : Forest) {s t : Set ℂ} (hs : IsCompact s) (ht : IsCompact t)
    (es : s.Nonempty) (et : t.Nonempty) {ε : ℝ} (hd : Metric.hausdorffDist s t ≤ ε) :
    Metric.hausdorffDist (convexHull ℝ s) (convexHull ℝ t) ≤ ε ∧
    (∀ q, |support s q - support t q| ≤ ‖q‖*ε) ∧ |T.m s-T.m t| ≤ T.perimeter*ε := by
  have a := compact_nearest hs ht es et hd
  have b := compact_nearest (ε := ε) ht hs et es (by rw [Metric.hausdorffDist_comm]; exact hd)
  let x := es.some
  have hx := es.some_mem
  obtain ⟨_,_,h⟩ := a x hx
  refine ⟨hausdorff_hull_le (dist_nonneg.trans h) a b,?_,?_⟩
  · intro q
    have u := support_le_of_near es ht a q
    have v := support_le_of_near et hs b q
    exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  · have u := T.near hs es ht et a
    have v := T.near ht et hs es b
    exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem timed_score (T : Forest) (γ : Curve) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ (u : ℕ → unitInterval) (N : ℕ), Monotone u → u 0 = 0 → u N = 1 →
      (∀ i < N, dist (u i) (u (i+1)) ≤ δ) →
      |T.m (range (timed γ u N))-T.m (range γ)| ≤ T.perimeter * ε := by
  obtain ⟨δ,hd,h⟩ := timed_uniform γ hε
  refine ⟨δ,hd,?_⟩
  intro u N mono h0 hN mesh
  have bound := h u N mono h0 hN mesh
  have d : Metric.hausdorffDist (range (timed γ u N)) (range γ) ≤ ε := by
    apply Metric.hausdorffDist_le_of_mem_dist hε.le
    · rintro _ ⟨t,rfl⟩
      exact ⟨_,mem_range_self t,bound t⟩
    · rintro _ ⟨t,rfl⟩
      exact ⟨_,mem_range_self t,by rw [dist_comm]; exact bound t⟩
  exact (compact_perturbation T (isCompact_range (timed_continuous γ u N))
    (isCompact_range γ.continuous) (range_nonempty _) (range_nonempty _) d).2.2

end Bellman.Analysis
