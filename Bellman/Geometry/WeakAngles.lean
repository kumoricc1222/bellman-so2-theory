import Bellman.Geometry.Perturb

open Set
open scoped Classical
namespace Bellman.Geometry
open Bellman.SO2

/-- The strict-contact traversal also permits repeated normal directions.
The labels must be distinct. -/
theorem cyclic_weak_angle_strict_contacts {α : Type*} {xs : List ℂ} {marks : List α}
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    {cut : ℝ} (hcut : ∀ x ∈ xs, ¬ StrictSupportOn {x | x ∈ xs} (cis cut) x)
    (point : α → ℂ) (ang : α → ℝ) (hm : marks.Nodup)
    (hp : ∀ i ∈ marks, point i ∈ xs ∧ ang i ∈ Ioo cut (cut+2*Real.pi) ∧
      StrictSupportOn {x | x ∈ xs} (cis (ang i)) (point i))
    (hs : marks.Pairwise (fun i j => ang i ≤ ang j)) (hne : marks ≠ []) :
    ∃ order : List α, CyclicEndRemoval marks order ∧
      ∃ bs : List (List α), order = bs.flatten ∧
        List.Forall₂ (fun ms x => ms.Perm (marks.filter (fun i => decide (point i = x))))
          bs (xs.filter (fun x => decide (∃ i ∈ marks, point i = x))) := by
  classical
  obtain ⟨f,hf,hf'⟩ := perturb_strict_contacts (List.finite_toSet xs) point ang marks hm hs
    (fun i hi => (hp i hi).2.2) cut (fun i hi => (hp i hi).2.1.1)
  apply cyclic_marked_traversal hn he hmin hcut point f
  · intro i hi
    exact ⟨(hp i hi).1, ⟨(hf' i hi).1, (hf' i hi).2.1.trans (hp i hi).2.1.2⟩,
      (hf' i hi).2.2⟩
  · exact hf
  · exact hne

end Bellman.Geometry
