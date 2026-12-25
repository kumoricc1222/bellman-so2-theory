import Bellman.Geometry.WeakAngles
import Bellman.Geometry.Contacts

open Set Bellman.SO2 Filter Topology
open scoped Classical
namespace Bellman.General

/-- First separate the ordered sides of every face by the same small tilt.
Then resolve repetitions inside each endpoint with the strict-contact lemma. -/
theorem strictify_marks {α : Type*} {xs : List ℂ} {marks : List α}
    {cut : ℝ}
    (point : α → ℂ) (ang side : α → ℝ) (hm : marks.Nodup)
    (hp : ∀ i ∈ marks, point i ∈ xs ∧ ang i ∈ Ioo cut (cut+2*Real.pi) ∧
      SupportsOn {x | x ∈ xs} (cis (ang i)) (point i))
    (hs : ∀ i ∈ marks, side i = 1 ∨ side i = -1)
    (ht : ∀ i ∈ marks, ∀ y ∈ xs, y ≠ point i →
      dot (cis (ang i)) y = dot (cis (ang i)) (point i) →
      side i * dot (Complex.I * cis (ang i)) y < side i * dot (Complex.I * cis (ang i)) (point i))
    (sorted : marks.Pairwise (fun i j => ang i < ang j ∨ (ang i = ang j ∧ side i ≤ side j)))
    : ∃ g : α → ℝ, marks.Pairwise (fun i j => g i < g j) ∧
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
    filter_upwards [(limit i).eventually (isOpen_Ioo.mem_nhds hw),self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with u hu h₁ h₂
    exact ⟨hx,hu,b u ⟨h₁,h₂⟩⟩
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
  obtain ⟨g,hg,hg'⟩ := Bellman.Geometry.perturb_strict_contacts (List.finite_toSet xs) point (f u) marks hm
    hsort (fun i hi => (hu i hi).2.2) cut (fun i hi => (hu i hi).2.1.1)
  exact ⟨g,hg,fun i hi => ⟨(hu i hi).1, ⟨(hg' i hi).1,
    (hg' i hi).2.1.trans (hu i hi).2.1.2⟩, (hg' i hi).2.2⟩⟩

/-- First separate the ordered sides of every face by the same small tilt.
Then resolve repetitions inside each endpoint with the strict-contact lemma. -/
theorem simultaneous_marks {α : Type*} {xs : List ℂ} {marks : List α}
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    {cut : ℝ} (hcut : ∀ x ∈ xs, ¬ StrictSupportOn {x | x ∈ xs} (cis cut) x)
    (point : α → ℂ) (ang side : α → ℝ) (hm : marks.Nodup)
    (hp : ∀ i ∈ marks, point i ∈ xs ∧ ang i ∈ Ioo cut (cut+2*Real.pi) ∧
      SupportsOn {x | x ∈ xs} (cis (ang i)) (point i))
    (hs : ∀ i ∈ marks, side i = 1 ∨ side i = -1)
    (ht : ∀ i ∈ marks, ∀ y ∈ xs, y ≠ point i →
      dot (cis (ang i)) y = dot (cis (ang i)) (point i) →
      side i * dot (Complex.I * cis (ang i)) y < side i * dot (Complex.I * cis (ang i)) (point i))
    (sorted : marks.Pairwise (fun i j => ang i < ang j ∨ (ang i = ang j ∧ side i ≤ side j)))
    (hne : marks ≠ []) :
    ∃ order : List α, CyclicEndRemoval marks order ∧
      ∃ bs : List (List α), order = bs.flatten ∧
        List.Forall₂ (fun ms x => ms.Perm (marks.filter (fun i => decide (point i = x))))
          bs (xs.filter (fun x => decide (∃ i ∈ marks, point i = x))) := by
  obtain ⟨g,hg,hg'⟩ := strictify_marks point ang side hm hp hs ht sorted
  exact cyclic_marked_traversal hn he hmin hcut point g hg' hg hne

end Bellman.General
