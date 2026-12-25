import Bellman.SO2.WeakMarkedBoundary
import Bellman.SO2.Chronological
import Mathlib.Data.List.Nodup

/-! The marks obtained by cyclic boundary removal inherit the vertex visit
times. Their shortcut length is bounded by the original traversal. -/

namespace Bellman.SO2
open List

theorem EndRemoval.perm {α : Type*} {xs ys : List α} (h : EndRemoval xs ys) : ys.Perm xs := by
  induction h with
  | nil => exact .nil
  | front a _ ih => exact ih.cons a
  | back a _ ih => exact (ih.cons a).trans (List.perm_append_singleton a _).symm

theorem CyclicEndRemoval.perm {α : Type*} {xs ys : List α} (h : CyclicEndRemoval xs ys) :
    ys.Perm xs := by
  obtain ⟨l,r,a,rest,rfl,rfl,h⟩ := h
  exact (h.perm.cons a).trans (List.perm_append_comm.cons a |>.trans List.perm_middle.symm)

private theorem mem_block_of_mem_flatten {α β : Type*} {bs : List (List α)} {xs : List β}
    {R : α → β → Prop}
    (h : List.Forall₂ (fun ms x => ∀ i ∈ ms, R i x) bs xs) {i : α} (hi : i ∈ bs.flatten) :
    ∃ x ∈ xs, R i x := by
  induction h with
  | nil => simp at hi
  | @cons ms x bs xs h₁ h₂ ih =>
    rcases List.mem_append.mp (by simpa only [List.flatten_cons] using hi) with him | hib
    · exact ⟨x, List.mem_cons_self, h₁ i him⟩
    · obtain ⟨v,hv,hR⟩ := ih hib
      exact ⟨v,List.mem_cons_of_mem _ hv,hR⟩

theorem time_sorted_of_visit_blocks {α : Type*} {xs marksVisit : List ℂ} {bs : List (List α)}
    (point : α → ℂ) (h : List.Forall₂ (fun ms x => ∀ i ∈ ms, point i = x) bs marksVisit)
    (hsub : marksVisit <+ xs) (hn : xs.Nodup) :
    bs.flatten.Pairwise (fun i j => xs.idxOf (point i) ≤ xs.idxOf (point j)) := by
  have hsorted : xs.Pairwise (fun x y => xs.idxOf x ≤ xs.idxOf y) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.idxOf_getElem hn i hi, List.idxOf_getElem hn j hj]
    exact hij.le
  have hsorted' := hsorted.sublist hsub
  clear hsub hsorted hn
  induction h with
  | nil => simp
  | @cons ms x bs vs h₁ h₂ ih =>
    rw [List.flatten_cons, List.pairwise_append]
    refine ⟨List.pairwise_of_forall_mem_list (fun i hi j hj => by rw [h₁ i hi,h₁ j hj]),
      ih hsorted'.of_cons, fun i hi j hj => ?_⟩
    obtain ⟨y,hy,hjy⟩ := mem_block_of_mem_flatten h₂ hj
    rw [h₁ i hi,hjy]
    exact List.rel_of_pairwise_cons hsorted' hy

/-- Convert a block witness into the ordered finite indices used by the
length estimate and by strict-time barriers. -/
theorem chronological_mark_times {α : Type*} {xs : List ℂ} {order : List α}
    (point : α → ℂ) (hm : ∀ i, point i ∈ xs) (hn : xs.Nodup)
    {marksVisit : List ℂ} (hsub : marksVisit <+ xs)
    {bs : List (List α)} (hbs : List.Forall₂ (fun ms x => ∀ i ∈ ms, point i = x) bs marksVisit)
    (horder : order = bs.flatten) :
    ∃ time : α → Fin xs.length,
      (∀ i, xs.get (time i) = point i) ∧
      (∀ i, (time i).val = xs.idxOf (point i)) ∧
      order.Pairwise (fun i j => time i ≤ time j) ∧
      chainLength (order.map point) ≤ chainLength xs := by
  let time (i : α) : Fin xs.length := ⟨xs.idxOf (point i),List.idxOf_lt_length (hm i)⟩
  have ht (i : α) : xs.get (time i) = point i := List.getElem_idxOf (List.idxOf_lt_length (hm i))
  have hs : order.Pairwise (fun i j => time i ≤ time j) := horder ▸ time_sorted_of_visit_blocks point hbs hsub hn
  refine ⟨time,ht,fun _ => rfl,hs,?_⟩
  simpa only [ht] using chainLength_map_le_of_ordered xs time order hs

theorem idxOf_lt_of_mark_time_lt {α : Type*} [DecidableEq α] {xs : List α} {time : α → ℕ}
    (h : xs.Pairwise (fun i j => time i ≤ time j)) {i j : α}
    (hi : i ∈ xs) (hj : j ∈ xs) (ht : time i < time j) :
    xs.idxOf i < xs.idxOf j := by
  have ti := List.idxOf_lt_length hi
  have tj := List.idxOf_lt_length hj
  have hia := List.getElem_idxOf ti
  have hjb := List.getElem_idxOf tj
  by_contra! hle
  rcases hle.lt_or_eq with hlt | heq
  · have hbad := (List.pairwise_iff_getElem.mp h) _ _ tj ti hlt
    rw [hia,hjb] at hbad
    exact (not_lt_of_ge hbad) ht
  · have he : xs[xs.idxOf j]'tj = xs[xs.idxOf i]'ti := by congr 1
    exact ht.ne (congrArg time (hia.symm.trans (he.symm.trans hjb)))

end Bellman.SO2
