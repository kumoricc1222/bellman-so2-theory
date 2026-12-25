import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

namespace Bellman.Geometry

/-- Two lists ordered by the same linear order have a common refinement
that contains each label once and preserves both orders. -/
theorem common_sorted_refinement {α : Type*} [LinearOrder α] (xs ys : List α)
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hxs : xs.Sorted (· ≤ ·)) (hys : ys.Sorted (· ≤ ·)) :
    ∃ zs : List α, zs.Nodup ∧ zs.Sorted (· ≤ ·) ∧
      xs.Sublist zs ∧ ys.Sublist zs ∧ ∀ a, a ∈ zs ↔ a ∈ xs ∨ a ∈ ys := by
  classical
  let s := (xs ++ ys).toFinset
  let zs := s.sort (· ≤ ·)
  have hz : ∀ a, a ∈ zs ↔ a ∈ xs ∨ a ∈ ys := by
    intro a
    simp [zs, s]
  have hzx : xs.Subset zs := fun a ha => (hz a).2 (Or.inl ha)
  have hzy : ys.Subset zs := fun a ha => (hz a).2 (Or.inr ha)
  exact ⟨zs, Finset.sort_nodup _ _, Finset.sort_sorted _ _,
    List.sublist_of_subperm_of_sorted (List.subperm_of_subset hx hzx) hxs (Finset.sort_sorted _ _),
    List.sublist_of_subperm_of_sorted (List.subperm_of_subset hy hzy) hys (Finset.sort_sorted _ _), hz⟩

end Bellman.Geometry

