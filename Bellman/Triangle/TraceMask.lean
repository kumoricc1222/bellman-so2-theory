import Bellman.Triangle.ProfileChord
import Bellman.Calibration.GapCuts

open Bellman.Calibration
noncomputable section
namespace Bellman.General

/-- The block underlying the two actual angular cuts can be expanded by
any family of vertex words. After erasing arbitrary labels, the resulting
ranked interval in the rotated word is exactly the remaining labels.
Its two possible integer masks include the empty and full cases. -/
theorem TraceBlock.masks {boundary p q tail : List ℂ}
    (h : TraceBlock boundary p q tail) {α : Type*}
    (word : ℂ → List α) (keep : α → Bool) :
    ∃ l r pre mid post, boundary = l ++ r ∧ r ++ l = pre ++ mid ++ post ∧
      ShiftCut l r pre p ∧ ShiftCut l r (pre ++ mid) q ∧
      let labels := ((r ++ l).flatMap word).filter keep
      let i := ((pre.flatMap word).filter keep).length
      let j := (((pre ++ mid).flatMap word).filter keep).length
      let k := labels.length
      i ≤ j ∧ j ≤ k ∧
      (gapSlice labels i j).Perm ((tail.flatMap word).filter keep) ∧
      (∑ n ∈ (gapSlice (List.range k) i j).toFinset, (2:ℤ)^n) = 2^j - 2^i ∧
      (∑ n ∈ Finset.range k \ (gapSlice (List.range k) i j).toFinset, (2:ℤ)^n) =
        (2^k - 1) - (2^j - 2^i) := by
  obtain ⟨l,r,a,b,c,hb,hr,hperm,hp,hq⟩ := h
  refine ⟨l,r,a,b,c,hb,hr,hp,hq,?_⟩
  dsimp only
  rw [hr]
  have hij : ((a.flatMap word).filter keep).length ≤
      (((a ++ b).flatMap word).filter keep).length := by
    simp only [List.flatMap_append,List.filter_append,List.length_append]
    omega
  have hjk : (((a ++ b).flatMap word).filter keep).length ≤
      (((a ++ b ++ c).flatMap word).filter keep).length := by
    simp only [List.flatMap_append,List.filter_append,List.length_append]
    omega
  refine ⟨hij,hjk,?_,gap_mask hij hjk,gap_mask_complement hij hjk⟩
  simp only [gapSlice,List.flatMap_append,List.filter_append,List.take_left,
    List.drop_left]
  exact (hperm.flatMap_right word).filter keep

/-- Deleting whole zero-load blocks preserves the force represented by
the selected interval, including a cut pair through the seam. -/
theorem TraceBlock.force {boundary p q tail : List ℂ}
    (h : TraceBlock boundary p q tail) {α : Type*}
    (word : ℂ → List α) (keep : α → Bool) (f : α → ℂ)
    (zero : ∀ x ∈ tail.flatMap word, keep x = false → f x = 0) :
    ∃ l r pre mid post, boundary = l ++ r ∧ r ++ l = pre ++ mid ++ post ∧
      ShiftCut l r pre p ∧ ShiftCut l r (pre ++ mid) q ∧
      let labels := ((r ++ l).flatMap word).filter keep
      let i := ((pre.flatMap word).filter keep).length
      let j := (((pre ++ mid).flatMap word).filter keep).length
      ((gapSlice labels i j).map f).sum = ((tail.flatMap word).map f).sum := by
  obtain ⟨l,r,a,b,c,hb,hr,hp,hq,_,_,perm,_,_⟩ := h.masks word keep
  refine ⟨l,r,a,b,c,hb,hr,hp,hq,(perm.map f).sum_eq.trans ?_⟩
  have he := cut_force_filter keep f (tail.flatMap word) (tail.flatMap word).length zero
  rw [take_filter_rank,List.take_length] at he
  exact he

end Bellman.General
