import Bellman.SO2.SupportOrder
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.List.Dedup

/-! Reduction of a finite chain to a shortest traversal of its extreme vertices. -/

open Set

namespace Bellman.SO2

private theorem length_insert_vertex (a b : ℂ) (xs : List ℂ) :
    chainLength (a::xs) ≤ chainLength (a::b::xs) := by
  cases xs with
  | nil => simpa only [chainLength, add_zero] using norm_nonneg (b-a)
  | cons x xs =>
    have h := norm_add_le (x-b) (b-a)
    rw [show x-b+(b-a) = x-a by abel] at h
    simp only [chainLength]
    linarith only [h]

private theorem chainLength_cons_of_sublist {xs ys : List ℂ} (h : ys.Sublist xs) (a : ℂ) :
    chainLength (a::ys) ≤ chainLength (a::xs) := by
  induction h generalizing a with
  | slnil => simp
  | cons b h ih => exact (ih a).trans (length_insert_vertex a b _)
  | cons₂ b h ih =>
    change ‖b-a‖+chainLength (b::_) ≤ ‖b-a‖+chainLength (b::_)
    exact add_le_add_left (ih b) _

theorem chainLength_le_of_sublist {xs ys : List ℂ} (h : ys.Sublist xs) :
    chainLength ys ≤ chainLength xs := by
  have hprepend (x : ℂ) (zs : List ℂ) : chainLength zs ≤ chainLength (x::zs) := by
    cases zs with
    | nil => simp [chainLength]
    | cons y ys => exact le_add_of_nonneg_left (norm_nonneg (y-x))
  induction h with
  | slnil => rfl
  | cons x h ih => exact ih.trans (hprepend x _)
  | cons₂ x h _ => exact chainLength_cons_of_sublist h x

/-- The same finite convex hull has a shortest traversal using its extreme points once each. -/
theorem exists_shortest_extreme_traversal (xs : List ℂ) :
    ∃ ys : List ℂ,
      ys.Nodup ∧
      {y | y ∈ ys} = (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ ∧
      convexHull ℝ {y | y ∈ ys} = convexHull ℝ {x | x ∈ xs} ∧
      chainLength ys ≤ chainLength xs ∧
      ∀ zs : List ℂ, zs.Perm ys → chainLength ys ≤ chainLength zs := by
  classical
  let S : Set ℂ := {x | x ∈ xs}
  let K := convexHull ℝ S
  let E := K.extremePoints ℝ
  let extremeList := xs.dedup.filter (fun x => decide (x ∈ E))
  have hKS : E ⊆ S := extremePoints_convexHull_subset
  have hE : {x | x ∈ extremeList} = E := by
    ext x
    simp only [extremeList, mem_setOf_eq, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hKS h,h⟩⟩
  have hsub : extremeList.Sublist xs := List.filter_sublist.trans (List.dedup_sublist xs)
  have hS : S.Finite := by
    change {x | x ∈ xs}.Finite
    exact xs.finite_toSet
  have hEfin : E.Finite := hS.subset hKS
  have hHull : convexHull ℝ E = K := by
    rw [← hEfin.isCompact_convexHull.isClosed.closure_eq]
    exact closure_convexHull_extremePoints hS.isCompact_convexHull (convex_convexHull ℝ S)
  obtain ⟨ys, hp, hmin⟩ := exists_shortest_order extremeList
  have hys : {x | x ∈ ys} = E := by
    rw [← hE]
    ext x
    exact hp.mem_iff
  have hN := (List.nodup_dedup xs).sublist
    (List.filter_sublist : extremeList.Sublist xs.dedup)
  refine ⟨ys, hp.symm.nodup hN, hys, ?_,
    (hmin _ (List.Perm.refl _)).trans (chainLength_le_of_sublist hsub), ?_⟩
  · change convexHull ℝ {y | y ∈ ys} = K
    rwa [hys]
  · exact fun zs hz => hmin zs (hz.trans hp)

end Bellman.SO2
