import Bellman.Triangle.Simultaneous

open Set Bellman.SO2
open scoped Classical
namespace Bellman.General

/-- Pick the scan once, independently of all future marks.  Even an
initially empty vertex has its scan side fixed.  For any compatible
refinement, erasing new labels recovers exactly the old chronology. -/
theorem coherent_marks {α : Type*} {xs : List ℂ}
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
      (_hp : ∀ i ∈ marks, point i ∈ xs ∧ ang i ∈ Ioo cut (cut+2*Real.pi) ∧
      SupportsOn {x | x ∈ xs} (cis (ang i)) (point i))
      (_hs : ∀ i ∈ marks, side i = 1 ∨ side i = -1)
      (_ht : ∀ i ∈ marks, ∀ y ∈ xs, y ≠ point i →
      dot (cis (ang i)) y = dot (cis (ang i)) (point i) →
      side i * dot (Complex.I * cis (ang i)) y < side i * dot (Complex.I * cis (ang i)) (point i))
      (_sorted : marks.Pairwise (fun i j => ang i < ang j ∨ (ang i = ang j ∧ side i ≤ side j)))
      (_ : marks ≠ []), CyclicEndRemoval marks (scan marks).flatten := by
  obtain ⟨boundary,angle,hp,hccw,hangle,ha⟩ := sort_vertices_at_cut hn he hcut
  have hcy := cyclic_endRemoval_of_shortest (convex_convexHull ℝ {x | x ∈ xs})
    hccw hp.symm hne hn he hmin
  obtain ⟨s,hs,hf⟩ := hcy.uniform_scan (β := α)
  let blocks (ms : List α) (x : ℂ) := ms.filter (fun i => decide (point i = x))
  refine ⟨fun ms => s (blocks ms), fun ms => (hs _).1, ?_, ?_⟩
  · intro ms p
    rw [hf]
    have eq : (fun v => (blocks ms v).filter p) = blocks (ms.filter p) := by
      funext v
      exact List.filter_comm _ _ _
    rw [eq]
  · intro ms ang side hm hp' sides tilt sorted hne'
    obtain ⟨g,hg,hg'⟩ := strictify_marks point ang side hm hp' sides tilt sorted
    have hflat : boundary.flatMap (blocks ms) = ms :=
      flatten_at_cut hn hcut hp hangle ha point g hg' hg
    have hr := (hs (blocks ms)).2
    rw [hflat] at hr
    exact hr hne'

end Bellman.General
