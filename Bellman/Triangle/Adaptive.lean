import Bellman.Triangle.Escape
import Bellman.SO2.Harmonic
open Set Bellman.SO2
noncomputable section
namespace Bellman.General

/-- The support envelope of the unvisited set and the envelope of the visited
set exchange order. No strict angular gap is needed. -/
theorem adaptive_face {U V : Set ℂ} (hu : IsCompact U) (hv : IsCompact V)
    (disj : Disjoint U V) {l r : ℝ} (h : l ≤ r)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ V)
    (hl : dot (cis l) x = support (U ∪ V) (cis l))
    (hr : dot (cis r) y = support (U ∪ V) (cis r)) :
    ∃ t ∈ Icc l r, ∃ u ∈ U, ∃ v ∈ V, u ≠ v ∧
      dot (cis t) u = support (U ∪ V) (cis t) ∧
      dot (cis t) v = support (U ∪ V) (cis t) := by
  have eu : U.Nonempty := ⟨x,hx⟩
  have ev : V.Nonempty := ⟨y,hy⟩
  let f := fun t => support V (cis t) - support U (cis t)
  have c : Continuous f := ((support_cont hv ev).comp continuous_cis).sub
    ((support_cont hu eu).comp continuous_cis)
  have a : f l ≤ 0 := sub_nonpos.mpr ((support_mono ev (hu.union hv)
    subset_union_right _).trans (hl.ge.trans (dot_le_support hu hx _)))
  have b : 0 ≤ f r := sub_nonneg.mpr ((support_mono eu (hu.union hv)
    subset_union_left _).trans (hr.ge.trans (dot_le_support hv hy _)))
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc h c.continuousOn (show 0 ∈ Icc (f l) (f r) from ⟨a,b⟩)
  have d : support V (cis t) = support U (cis t) := sub_eq_zero.mp eq
  have z : support (U ∪ V) (cis t) = support U (cis t) := by
    apply le_antisymm _ (support_mono eu (hu.union hv) subset_union_left _)
    apply support_le (eu.mono subset_union_left)
    rintro p (hp|hp)
    · exact dot_le_support hu hp _
    · exact (dot_le_support hv hp _).trans_eq d
  obtain ⟨u,hu',eu'⟩ := support_attained hu eu (cis t)
  obtain ⟨v,hv',ev'⟩ := support_attained hv ev (cis t)
  exact ⟨t,ht,u,hu',v,hv',fun he => Set.disjoint_left.mp disj (he ▸ hu') hv',
    eu'.trans z.symm,ev'.trans (d.trans z.symm)⟩

theorem split_face (n x y : ℂ) (H t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hx : dot n x = H) (hy : dot n y = H) :
    0 ≤ 1-t ∧ 0 ≤ t ∧ (1-t) • n + t • n = n ∧
    dot ((1-t) • n) x + dot (t • n) y = H ∧
    dot n ((1-t) • x + t • y) = H := by
  refine ⟨sub_nonneg.mpr ht.2,ht.1,?_,?_,?_⟩
  · rw [← add_smul,sub_add_cancel,one_smul]
  · rw [smul_dot,smul_dot,hx,hy]; ring
  · rw [dot_add,dot_smul,dot_smul,hx,hy]; ring
end Bellman.General
