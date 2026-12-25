import Bellman.Triangle.Coherent
import Bellman.Certification.Angular
import Bellman.Geometry.ChainTimes

open Set Bellman.SO2 Filter Topology
open scoped Classical
namespace Bellman.General

/-- First separate the ordered sides of every face by the same small tilt.
Then resolve repetitions inside each endpoint with the strict-contact lemma. -/
theorem seam_tilt {α : Type*} {xs : List ℂ} {marks : List α}
    {cut : ℝ}
    (point : α → ℂ) (ang side : α → ℝ) (_hm : marks.Nodup)
    (hp : ∀ i ∈ marks, point i ∈ xs ∧ ang i ∈ Icc cut (cut+2*Real.pi) ∧
      SupportsOn {x | x ∈ xs} (cis (ang i)) (point i))
    (seam : ∀ i ∈ marks, (ang i = cut → side i = 1) ∧ (ang i = cut+2*Real.pi → side i = -1))
    (hs : ∀ i ∈ marks, side i = 1 ∨ side i = -1)
    (ht : ∀ i ∈ marks, ∀ y ∈ xs, y ≠ point i →
      dot (cis (ang i)) y = dot (cis (ang i)) (point i) →
      side i * dot (Complex.I * cis (ang i)) y < side i * dot (Complex.I * cis (ang i)) (point i))
    (sorted : marks.Pairwise (fun i j => ang i < ang j ∨ (ang i = ang j ∧ side i ≤ side j)))
    : ∃ g : α → ℝ, marks.Pairwise (fun i j => g i ≤ g j) ∧
      ∀ i ∈ marks, point i ∈ xs ∧ g i ∈ Ioo cut (cut+2*Real.pi) ∧
        StrictSupportOn {x | x ∈ xs} (cis (g i)) (point i) := by
  let f (u : ℝ) (i : α) := ang i + side i*u
  have limit (i : α) : Tendsto (fun u => f u i) (𝓝[>] 0) (𝓝 (ang i)) := by
    have c : Continuous (fun u => f u i) := by unfold f; fun_prop
    simpa [f] using c.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  have fin := List.finite_toSet marks
  have a : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i ∈ marks, point i ∈ xs ∧
      f u i ∈ Ioo cut (cut+2*Real.pi) ∧ StrictSupportOn {x | x ∈ xs} (cis (f u i)) (point i) := by
    apply (eventually_all_finite fin).mpr
    intro i hi
    obtain ⟨hx,hw,hsup⟩ := hp i hi
    obtain ⟨δ,hδ,b⟩ := strict_support_after_tilt (List.finite_toSet xs)
      (hs i hi) hsup (ht i hi)
    have left : ∀ᶠ u in 𝓝[>] (0:ℝ), cut < f u i := by
      rcases hw.1.eq_or_lt with h|h
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hu' : 0 < u := hu
        simp only [f,(seam i hi).1 h.symm,one_mul]; linarith
      · exact (limit i).eventually_const_lt h
    have right : ∀ᶠ u in 𝓝[>] (0:ℝ), f u i < cut+2*Real.pi := by
      rcases hw.2.eq_or_lt with h|h
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hu' : 0 < u := hu
        simp only [f,(seam i hi).2 h,neg_one_mul]; linarith
      · exact (limit i).eventually_lt_const h
    filter_upwards [left,right,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with u hl hr h₁ h₂
    exact ⟨hx,⟨hl,hr⟩,b u ⟨h₁,h₂⟩⟩
  have b : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i ∈ marks, ∀ j ∈ marks,
      ang i < ang j → f u i < f u j := by
    apply (eventually_all_finite fin).mpr
    intro i _
    apply (eventually_all_finite fin).mpr
    intro j _
    by_cases h : ang i < ang j
    · exact ((limit i).eventually_lt (limit j) h).mono (fun _ e _ => e)
    · exact Eventually.of_forall fun _ e => (h e).elim
  obtain ⟨u,hu,hb,hu0⟩ := (a.and (b.and (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from
    self_mem_nhdsWithin))).exists
  have hsort : marks.Pairwise (fun i j => f u i ≤ f u j) := by
    apply sorted.imp_of_mem
    intro i j hi hj e
    rcases e with l|⟨l,r⟩
    · exact (hb i hi j hj l).le
    · unfold f; rw [l]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right r hu0.le)
  exact ⟨f u,hsort,hu⟩

/-- One common scan also allows both copies of the seam. At the left
end use the outgoing endpoint, at the right end the incoming endpoint. -/
theorem coherent_closed_marks {α : Type*} {xs : List ℂ}
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    (hne : xs ≠ []) {cut : ℝ}
    (hcut : ∀ x ∈ xs, ¬ StrictSupportOn {x | x ∈ xs} (cis cut) x)
    (point : α → ℂ) :
    ∃ scan : List α → List (List α),
      (∀ marks, List.Forall₂
        (fun ms x => ms.Perm (marks.filter (fun i => decide (point i = x)))) (scan marks) xs) ∧
      (∀ marks p, (scan marks).flatten.filter p = (scan (marks.filter p)).flatten) ∧
      ∀ (marks : List α) (ang side : α → ℝ) (_hm : marks.Nodup)
      (_hp : ∀ i ∈ marks, point i ∈ xs ∧ ang i ∈ Icc cut (cut+2*Real.pi) ∧
      SupportsOn {x | x ∈ xs} (cis (ang i)) (point i))
      (_seam : ∀ i ∈ marks, (ang i = cut → side i = 1) ∧ (ang i = cut+2*Real.pi → side i = -1))
      (_hs : ∀ i ∈ marks, side i = 1 ∨ side i = -1)
      (_ht : ∀ i ∈ marks, ∀ y ∈ xs, y ≠ point i →
      dot (cis (ang i)) y = dot (cis (ang i)) (point i) →
      side i * dot (Complex.I * cis (ang i)) y < side i * dot (Complex.I * cis (ang i)) (point i))
      (_sorted : marks.Pairwise (fun i j => ang i < ang j ∨ (ang i = ang j ∧ side i ≤ side j)))
      (_ : marks ≠ []), CyclicEndRemoval marks (scan marks).flatten := by
  obtain ⟨scan,blocks,proj,ok⟩ := coherent_marks hn he hmin hne hcut point
  refine ⟨scan,blocks,proj,?_⟩
  intro ms ang side nd hp seam hs ht sorted ne
  obtain ⟨g,hg,gp⟩ := seam_tilt point ang side nd hp seam hs ht sorted
  refine ok ms g (fun _ => 1) nd ?_ (by simp) ?_ ?_ ne
  · intro i hi
    refine ⟨(gp i hi).1,(gp i hi).2.1,?_⟩
    intro y hy
    by_cases e : y = point i
    · rw [e]
    · exact ((gp i hi).2.2 y hy e).le
  · intro i hi y hy e eq
    exact (((gp i hi).2.2 y hy e).ne eq).elim
  · exact hg.imp fun h => h.lt_or_eq.imp_right fun eq => ⟨eq,le_rfl⟩

/-- In a short slot between two witnesses at the same vertex, that
vertex remains a true support, even when the slot has zero width. -/
theorem same_vertex_slot {S : Set ℂ} {x : ℂ} {l r t : ℝ}
    (hl : SupportsOn S (cis l) x) (hr : SupportsOn S (cis r) x)
    (ht : t ∈ Icc l r) (hw : r-l < Real.pi) : SupportsOn S (cis t) x := by
  intro y hy
  have id (u : ℝ) : dot (cis u) x - dot (cis u) y =
      (x-y).re * Real.cos u + (x-y).im * Real.sin u := by simp [dot,cis_re,cis_im]; ring
  apply sub_nonneg.mp
  rw [id]
  apply harmonic_lower le_rfl ht hw
  · rw [← id]; exact sub_nonneg.mpr (hl y hy)
  · rw [← id]; exact sub_nonneg.mpr (hr y hy)

/-- Alternating visited and unvisited witnesses are impossible, also
with equal timestamps on either side of the cut. -/
theorem witness_arc {α : Type*} [DecidableEq α] {boundary visit : List α}
    (cy : CyclicEndRemoval boundary visit) (nd : boundary.Nodup)
    (f p m t : α) (sub : List.Sublist [f,p,m,t] boundary)
    (time : α → ℕ) (sorted : visit.Pairwise (fun a b => time a ≤ time b)) (k : ℕ) :
    (time f ≤ k → time m ≤ k → k < time t → time p ≤ k) ∧
    (k < time f → k < time m → time t ≤ k → k < time p) := by
  let keep := fun a => decide (a ∈ [f,p,m,t])
  have hp : boundary.filter keep = [f,p,m,t] := Bellman.Geometry.filter_sublist_labels sub nd
  have he : visit.filter keep ≠ [] := List.ne_nil_of_mem
    ((cy.perm.filter keep).mem_iff.mpr (show f ∈ boundary.filter keep by rw [hp]; simp))
  have h := cy.restrict keep he
  rw [hp] at h
  have hs := sorted.filter keep
  generalize visit.filter keep = v at h hs
  have hv := h.mem_orders
  change v ∈ [[f,p,m,t],[f,p,m,t],[f,p,t,m],[f,p,t,m],[f,t,p,m],[f,t,p,m],[f,t,m,p],[f,t,m,p],[p,m,t,f],[p,m,t,f],[p,m,f,t],[p,m,f,t],[p,f,m,t],[p,f,m,t],[p,f,t,m],[p,f,t,m],[m,t,f,p],[m,t,f,p],[m,t,p,f],[m,t,p,f],[m,p,t,f],[m,p,t,f],[m,p,f,t],[m,p,f,t],[t,f,p,m],[t,f,p,m],[t,f,m,p],[t,f,m,p],[t,m,f,p],[t,m,f,p],[t,m,p,f],[t,m,p,f]] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst v; simp at hs; omega

end Bellman.General
