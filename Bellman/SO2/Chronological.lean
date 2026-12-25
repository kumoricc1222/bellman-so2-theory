import Bellman.SO2.Polygonal

/-!
# Shortcuts in an ordered polygonal chain

The distance between two vertices is at most the intervening length.
Consequently, a finite selection in weakly increasing time, including
several selections of the same vertex, cannot lengthen the chain.
-/

namespace Bellman.SO2

theorem chainLength_drop_le (xs : List ℂ) (i : ℕ) :
    chainLength (xs.drop i) ≤ chainLength xs := by
  induction xs generalizing i with
  | nil => simp [chainLength]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.drop_succ_cons]
      apply (ih i).trans
      cases xs with
      | nil => simp [chainLength]
      | cons y ys => exact le_add_of_nonneg_left (norm_nonneg (y - x))

theorem norm_getElem_sub_le (xs : List ℂ) {i j : ℕ}
    (hi : i < xs.length) (hj : j < xs.length) (hij : i ≤ j) :
    ‖xs[j] - xs[i]‖ ≤ chainLength (xs.drop i) - chainLength (xs.drop j) := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simpa only [List.drop_succ_cons, List.getElem_cons_succ] using
          ih (by simpa using hi) (by simpa using hj) (Nat.le_of_succ_le_succ hij)
    | zero =>
      cases j with
      | zero => simp
      | succ j =>
        cases xs with
        | nil => simp at hj
        | cons y ys =>
          have hj' : j < (y :: ys).length := by simpa using hj
          have h := ih (i := 0) (j := j) (by simp) hj' (Nat.zero_le _)
          change ‖(y :: ys)[j]'hj' - y‖ ≤
            chainLength (y :: ys) - chainLength ((y :: ys).drop j) at h
          change ‖(y :: ys)[j]'hj' - x‖ ≤
            (‖y - x‖ + chainLength (y :: ys)) - chainLength ((y :: ys).drop j)
          rw [show (y :: ys)[j]'hj' - x = ((y :: ys)[j]'hj' - y) + (y - x) by abel]
          apply (norm_add_le _ _).trans
          linarith only [h]

theorem norm_sub_le_chainLength_of_mem {xs : List ℂ} {p q : ℂ} (hp : p ∈ xs) (hq : q ∈ xs) :
    ‖q - p‖ ≤ chainLength xs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  rcases le_total i j with h | h
  · exact (norm_getElem_sub_le xs hi hj h).trans
      ((sub_le_self _ (chainLength_nonneg _)).trans (chainLength_drop_le xs i))
  · rw [norm_sub_rev]
    exact (norm_getElem_sub_le xs hj hi h).trans
      ((sub_le_self _ (chainLength_nonneg _)).trans (chainLength_drop_le xs j))

private theorem chainLength_map_le_drop {α : Type*} (xs : List ℂ) (time : α → Fin xs.length)
    (ms : List α) (m : α)
    (h : (m :: ms).Pairwise (fun a b => time a ≤ time b)) :
    chainLength ((m :: ms).map (fun a => xs.get (time a))) ≤ chainLength (xs.drop (time m)) := by
  induction ms generalizing m with
  | nil => exact chainLength_nonneg _
  | cons u ms ih =>
    have h₀ := (List.pairwise_cons.mp h).1 u (List.mem_cons_self)
    have h₁ := ih u (List.pairwise_cons.mp h).2
    have h₂ := norm_getElem_sub_le xs (time m).isLt (time u).isLt h₀
    change ‖xs.get (time u) - xs.get (time m)‖ ≤ _ at h₂
    change ‖xs.get (time u) - xs.get (time m)‖ +
      chainLength ((u :: ms).map (fun a => xs.get (time a))) ≤ _
    exact (add_le_add h₂ h₁).trans_eq (sub_add_cancel _ _)

theorem chainLength_map_le_of_ordered {α : Type*} (xs : List ℂ) (time : α → Fin xs.length)
    (ms : List α) (h : ms.Pairwise (fun a b => time a ≤ time b)) :
    chainLength (ms.map (fun a => xs.get (time a))) ≤ chainLength xs := by
  cases ms with
  | nil => exact chainLength_nonneg _
  | cons m ms => exact (chainLength_map_le_drop xs time ms m h).trans (chainLength_drop_le xs _)

end Bellman.SO2
