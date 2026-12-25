import Bellman.SO2.MarkedChronology

open scoped Classical

namespace Bellman.Geometry
open Bellman.SO2

/-- Removing empty blocks leaves the expanded circular list unchanged. -/
theorem flatMap_filter_nonempty {α β : Type*} (block : α → List β) (xs : List α) :
    (xs.filter (fun x => decide (block x ≠ []))).flatMap block = xs.flatMap block := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : block x = []
    · simp only [List.filter_cons, decide_eq_true_eq, hx, ne_eq, not_true_eq_false, if_false, List.flatMap_cons, List.nil_append]
      exact ih
    · simp only [List.filter_cons, decide_eq_true_eq, hx, ne_eq, not_false_eq_true, if_true, List.flatMap_cons]
      rw [ih]

/-- Expand a cyclic route even when some vertices carry no marks. The empty
blocks disappear, while the remaining marks have a legal cyclic removal order. -/
theorem expand_with_empty_blocks {α β : Type*} (block : α → List β)
    {boundary visit : List α} (h : CyclicEndRemoval boundary visit)
    (hne : visit.filter (fun x => decide (block x ≠ [])) ≠ []) :
    ∃ bs : List (List β),
      List.Forall₂ (fun marks v => marks.Perm (block v)) bs
        (visit.filter (fun x => decide (block x ≠ []))) ∧
      CyclicEndRemoval (boundary.flatMap block) bs.flatten := by
  classical
  let keep := fun x => decide (block x ≠ [])
  have hr := h.restrict keep hne
  have hp : ∀ v ∈ visit.filter keep, block v ≠ [] := by
    intro v hv
    have := (List.mem_filter.mp hv).2
    simpa [keep] using this
  obtain ⟨bs, hb, hc⟩ := hr.expand_blocks block hp
  refine ⟨bs, hb, ?_⟩
  change CyclicEndRemoval ((boundary.filter keep).flatMap block) bs.flatten at hc
  dsimp only [keep] at hc
  rw [flatMap_filter_nonempty] at hc
  exact hc

/-- A legal expansion realizes weak chronological times in the original
visit list, even if multiple labels are assigned to one vertex. -/
theorem expansion_times {α : Type*} {xs : List ℂ} {order : List α}
    (point : α → ℂ) (hm : ∀ i, point i ∈ xs) (hn : xs.Nodup)
    {visit : List ℂ} (hs : List.Sublist visit xs) {bs : List (List α)}
    (hb : List.Forall₂ (fun ms x => ∀ i ∈ ms, point i = x) bs visit)
    (ho : order = bs.flatten) :
    ∃ time : α → Fin xs.length,
      (∀ i, xs.get (time i) = point i) ∧
      (∀ i, (time i).val = xs.idxOf (point i)) ∧
      order.Pairwise (fun i j => time i ≤ time j) ∧
      chainLength (order.map point) ≤ chainLength xs :=
  chronological_mark_times point hm hn hs hb ho

end Bellman.Geometry
