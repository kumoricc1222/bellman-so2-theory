import Bellman.SO2.SupportOrder
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Removing crossings from a shortest finite traversal

For two disjoint pairs of consecutive points, reverse the block between
the two edges. The strict triangle inequality shortens a proper crossing
while preserving the list of vertices with multiplicity.
-/

open Set

namespace Bellman.SO2

private theorem chainLength_append_head (pre : List ℂ) (a : ℂ) (ys : List ℂ) :
    chainLength (pre ++ a :: ys) = chainLength (pre ++ [a]) + chainLength (a :: ys) := by
  induction pre with
  | nil => simp [chainLength]
  | cons x pre ih =>
    cases pre with
    | nil => simp [chainLength]
    | cons y pre =>
      simp only [List.cons_append, chainLength] at *
      rw [ih]
      ring

theorem chainLength_reverse (xs : List ℂ) : chainLength xs.reverse = chainLength xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [List.reverse_cons, List.reverse_cons (a := y), List.append_assoc]
      change chainLength (ys.reverse ++ y :: [x]) = _
      rw [chainLength_append_head]
      rw [← List.reverse_cons, ih]
      simp only [chainLength]
      rw [norm_sub_rev x y]
      ring

private theorem separated_edges_length (pre mid post : List ℂ) (a b c d : ℂ) :
    chainLength (pre ++ (a :: b :: (mid ++ (c :: d :: post)))) =
      chainLength (pre ++ [a]) + ‖b-a‖ + chainLength (b :: (mid ++ [c]))
        + ‖d-c‖ + chainLength (d :: post) := by
  rw [chainLength_append_head pre a (b :: (mid ++ (c :: d :: post)))]
  change chainLength (pre ++ [a]) + (‖b-a‖ + chainLength ((b::mid) ++ c :: d :: post)) = _
  rw [chainLength_append_head (b::mid) c (d::post)]
  simp only [chainLength, List.cons_append]
  ring

private theorem reverse_middle (mid : List ℂ) (b c : ℂ) :
    (b :: (mid ++ [c])).reverse = c :: (mid.reverse ++ [b]) := by
  simp [List.reverse_cons, List.reverse_append, List.append_assoc]

/-- Reversing the middle block gives the usual strict two-edge uncrossing. -/
theorem exists_shorter_of_crossing (pre mid post : List ℂ) (a b c d : ℂ) {x : ℂ}
    (h₁ : Wbtw ℝ a x b) (h₂ : Wbtw ℝ c x d) (h₃ : ¬ Wbtw ℝ a x c) :
    ∃ ys : List ℂ, ys.Perm (pre ++ (a :: b :: (mid ++ (c :: d :: post)))) ∧
      chainLength ys < chainLength (pre ++ (a :: b :: (mid ++ (c :: d :: post)))) := by
  let ys := pre ++ (a :: c :: (mid.reverse ++ (b :: d :: post)))
  refine ⟨ys, ?_, ?_⟩
  · have he := (List.reverse_perm (b :: (mid ++ [c]))).append_right (d :: post)
    rw [reverse_middle] at he
    simpa only [ys, List.cons_append, List.append_assoc, List.singleton_append] using
      (he.cons a).append_left pre
  · unfold ys
    rw [separated_edges_length, separated_edges_length, ← reverse_middle, chainLength_reverse]
    have h₁' := (dist_add_dist_eq_iff (V := ℂ)).2 h₁
    have h₂' := (dist_add_dist_eq_iff (V := ℂ)).2 h₂
    have h₃' := (dist_lt_dist_add_dist_iff (V := ℂ)).2 h₃
    have h₄' := dist_triangle b x d
    rw [dist_comm a b] at h₁'
    rw [dist_comm c d, dist_comm c x] at h₂'
    rw [dist_comm a c] at h₃'
    rw [dist_comm b d] at h₄'
    rw [dist_comm a x] at h₁' h₃'
    rw [dist_comm x b] at h₁'
    rw [dist_comm x d] at h₂' h₄'
    simp only [dist_eq_norm] at h₁' h₂' h₃' h₄'
    linarith only [h₁', h₂', h₃', h₄']

/-- A shortest finite order cannot have a proper crossing of these two edges. -/
theorem shortest_order_no_crossing (pre mid post : List ℂ) (a b c d : ℂ)
    (hmin : ∀ ys : List ℂ, ys.Perm (pre ++ (a :: b :: (mid ++ (c :: d :: post)))) →
      chainLength (pre ++ (a :: b :: (mid ++ (c :: d :: post)))) ≤ chainLength ys)
    {x : ℂ} (h₁ : Wbtw ℝ a x b) (h₂ : Wbtw ℝ c x d) :
    Wbtw ℝ a x c := by
  classical
  by_contra hn
  obtain ⟨ys, hp, hl⟩ := exists_shorter_of_crossing pre mid post a b c d h₁ h₂ hn
  exact (not_lt_of_ge (hmin ys hp)) hl

end Bellman.SO2
