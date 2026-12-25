import Bellman.SO2.MarkedChronology

open Set
open scoped Classical
namespace Bellman.Geometry
open Bellman.SO2

theorem strict_support_neighborhood {S : Set ℂ} (hS : S.Finite) {x : ℂ} {t : ℝ}
    (ht : StrictSupportOn S (cis t) x) :
    ∃ δ > 0, ∀ u : ℝ, |u-t| < δ → StrictSupportOn S (cis u) x := by
  classical
  have he : ∀ᶠ u : ℝ in nhds t, StrictSupportOn S (cis u) x := by
    unfold StrictSupportOn at *
    have hf : {y ∈ S | y ≠ x}.Finite := hS.subset (fun _ hy => hy.1)
    have hh : ∀ᶠ u : ℝ in nhds t, ∀ y ∈ {y ∈ S | y ≠ x},
        dot (cis u) y < dot (cis u) x := by
      apply hf.eventually_all.mpr
      intro y hy
      have hc (z : ℂ) : Continuous (fun u : ℝ => dot (cis u) z) :=
        (continuous_dot z).comp continuous_cis |>.congr (fun u => dot_comm z (cis u))
      exact (hc y).continuousAt.eventually_lt (hc x).continuousAt (ht y hy.1 hy.2)
    filter_upwards [hh] with u hu
    intro y hy hyx
    exact hu y ⟨hy,hyx⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨δ, hδ, fun u hu => hb (by simpa [Metric.mem_ball, Real.dist_eq] using hu)⟩

theorem strict_support_left {S : Set ℂ} (hS : S.Finite) {x : ℂ} {lo t : ℝ}
    (hlt : lo < t) (ht : StrictSupportOn S (cis t) x) :
    ∃ u, lo < u ∧ u < t ∧ StrictSupportOn S (cis u) x := by
  obtain ⟨δ,hδ,h⟩ := strict_support_neighborhood hS ht
  obtain ⟨u,hu,hut⟩ := exists_between (max_lt hlt (sub_lt_self t hδ))
  refine ⟨u, (le_max_left _ _).trans_lt hu, hut, h u ?_⟩
  rw [abs_of_neg (sub_neg.mpr hut)]
  have := (le_max_right lo (t-δ)).trans_lt hu
  linarith

/-- Perturb a weakly ordered list of strictly exposed contacts. The
perturbation retains the order of labels, including repeated angles. -/
theorem perturb_strict_contacts {α : Type*} {S : Set ℂ} (hS : S.Finite)
    (point : α → ℂ) (ang : α → ℝ) (marks : List α) (hn : marks.Nodup)
    (hs : marks.Pairwise (fun i j => ang i ≤ ang j))
    (hp : ∀ i ∈ marks, StrictSupportOn S (cis (ang i)) (point i))
    (lo : ℝ) (hl : ∀ i ∈ marks, lo < ang i) :
    ∃ f : α → ℝ, marks.Pairwise (fun i j => f i < f j) ∧
      ∀ i ∈ marks, lo < f i ∧ f i < ang i ∧ StrictSupportOn S (cis (f i)) (point i) := by
  classical
  induction marks generalizing lo with
  | nil => exact ⟨ang, by simp, by simp⟩
  | cons a xs ih =>
    obtain ⟨u,hu,hua,huS⟩ := strict_support_left hS (hl a (by simp)) (hp a (by simp))
    have hux : ∀ i ∈ xs, u < ang i := fun i hi =>
      hua.trans_le ((List.pairwise_cons.mp hs).1 i hi)
    obtain ⟨g,hg,hg'⟩ := ih (List.nodup_cons.mp hn).2 (List.pairwise_cons.mp hs).2
      (fun i hi => hp i (by simp [hi])) u hux
    let f := Function.update g a u
    have he (i : α) (hi : i ∈ xs) : f i = g i := by
      exact Function.update_of_ne (fun h : i = a => (List.nodup_cons.mp hn).1 (h ▸ hi)) _ _
    have ha : f a = u := Function.update_self _ _ _
    refine ⟨f, List.pairwise_cons.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i hi
      rw [ha, he i hi]
      exact (hg' i hi).1
    · exact hg.imp_of_mem (fun hi hj hij => by rwa [he _ hi, he _ hj])
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [ha]
        exact ⟨hu,hua,huS⟩
      · rw [he i hi]
        exact ⟨hu.trans (hg' i hi).1, (hg' i hi).2⟩

end Bellman.Geometry
