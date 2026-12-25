import Bellman.SO2.ExtremeTraversal
import Bellman.SO2.GeometricBoundaryOrder

open Set Bellman.SO2
open scoped Classical Convex
namespace Bellman.Geometry

/-- Keep the first node of each value, discarding subsequent copies. -/
def firstVisits {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | a :: xs => a :: (firstVisits xs).filter (fun x => decide (a ≠ x))

@[simp] theorem mem_firstVisits {α : Type*} [DecidableEq α] {a : α} {xs : List α} :
    a ∈ firstVisits xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [firstVisits]
  | cons b xs ih =>
    by_cases h : a = b
    · simp [firstVisits,h]
    · simp [firstVisits,ih,h,Ne.symm h]

theorem firstVisits_sublist {α : Type*} [DecidableEq α] (xs : List α) :
    (firstVisits xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons a xs ih => exact (List.filter_sublist.trans ih).cons₂ a

theorem firstVisits_order {α : Type*} [DecidableEq α] (xs : List α) :
    (firstVisits xs).Pairwise (fun a b => xs.idxOf a < xs.idxOf b) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    rw [firstVisits,List.pairwise_cons]
    constructor
    · intro b hb
      have ne := of_decide_eq_true (List.mem_filter.mp hb).2
      rw [List.idxOf_cons_ne xs ne]
      simp
    · apply (ih.filter (fun x => decide (a ≠ x))).imp_of_mem
      intro b c hb hc h
      rw [List.idxOf_cons_ne xs (of_decide_eq_true (List.mem_filter.mp hb).2),
          List.idxOf_cons_ne xs (of_decide_eq_true (List.mem_filter.mp hc).2)]
      exact Nat.succ_lt_succ h

/-- The strict interior of a chord cannot be the first hit of an extreme
point. This includes a constant chord, where both endpoints equal the hit. -/
theorem extreme_chord_hit {K : Set ℂ} {x a b : ℂ} (hx : x ∈ K.extremePoints ℝ)
    (ha : a ∈ K) (hb : b ∈ K) (hm : x ∈ openSegment ℝ a b) : a = x ∧ b = x :=
  hx.2 ha hb hm

/-- The shortcut is chronological by *first* node index. The independently
minimized open traversal can be chosen as a permutation of this shortcut. -/
theorem first_extreme_traversal (xs : List ℂ) :
    ∃ first best : List ℂ, first.Sublist xs ∧ first.Nodup ∧
      first.Pairwise (fun a b => xs.idxOf a < xs.idxOf b) ∧
      (∀ x ∈ first, xs[xs.idxOf x]? = some x) ∧
      {x | x ∈ first} = (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ ∧
      convexHull ℝ {x | x ∈ first} = convexHull ℝ {x | x ∈ xs} ∧
      chainLength first ≤ chainLength xs ∧ best.Perm first ∧
      chainLength best ≤ chainLength first ∧
      ∀ zs : List ℂ, zs.Perm best → chainLength best ≤ chainLength zs := by
  let S : Set ℂ := {x | x ∈ xs}
  let E := (convexHull ℝ S).extremePoints ℝ
  let p := fun x => decide (x ∈ E)
  let first := (firstVisits xs).filter p
  have hsub : first.Sublist xs := List.filter_sublist.trans (firstVisits_sublist xs)
  have hsort : first.Pairwise (fun a b => xs.idxOf a < xs.idxOf b) :=
    (firstVisits_order xs).filter p
  have hn : first.Nodup := hsort.imp (fun {a b} h e => by subst b; exact (lt_irrefl _ h))
  have he : {x | x ∈ first} = E := by
    ext x
    simp only [first,p,mem_setOf_eq,List.mem_filter,mem_firstVisits,decide_eq_true_eq]
    have sub : E ⊆ S := extremePoints_convexHull_subset
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  obtain ⟨ys,_,he',hh,_,_⟩ := exists_shortest_extreme_traversal xs
  obtain ⟨best,hb,hmin⟩ := exists_shortest_order first
  refine ⟨first,best,hsub,hn,hsort,fun x h => List.getElem?_idxOf (hsub.subset h),he,
    ?_,chainLength_le_of_sublist hsub,hb,hmin _ (List.Perm.refl _),
    fun zs hz => hmin zs (hz.trans hb)⟩
  rw [he',show (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ = E from rfl] at hh
  rw [he,hh]

/-- Alternating points of an oriented polygon yield a proper crossing. -/
theorem alternating_interior_crossing {K : Set ℂ} (hK : Convex ℝ K)
    {a b c d : ℂ} (ha : a ∈ K.extremePoints ℝ) (hb : b ∈ K.extremePoints ℝ)
    (hc : c ∈ K) (hd : d ∈ K) {xs : List ℂ} (ho : OrientedBoundary xs)
    (hs : List.Sublist [a,c,b,d] xs) :
    ∃ x, Sbtw ℝ a x b ∧ Sbtw ℝ c x d := by
  have h1 := ho (((List.Sublist.refl [a,c,b]).append (List.nil_sublist [d])).trans hs)
  have h2 := ho ((((List.Sublist.refl [b,d]).cons c).cons₂ a).trans hs)
  have neg : sideOfChord a b c < 0 := by
    have eq : sideOfChord a b c = -sideOfChord a c b := by
      simp [sideOfChord,dot,Complex.mul_re,Complex.mul_im]; ring
    rw [eq]; exact neg_neg_of_pos h1
  obtain ⟨x,hab,hcd,_⟩ := extreme_chord_crosses_opposite_sides hK ha hb hc hd
    (mul_neg_of_neg_of_pos neg h2)
  have hx : sideOfChord a b x = 0 := by
    obtain ⟨t,_,ht⟩ := hab
    rw [← ht,AffineMap.lineMap_apply_module]
    simp [sideOfChord,dot,Complex.mul_re,Complex.mul_im]; ring
  have xc : x ≠ c := fun e => neg.ne (e ▸ hx)
  have xd : x ≠ d := fun e => h2.ne' (e ▸ hx)
  have st : Sbtw ℝ c x d := ⟨hcd,xc,xd⟩
  have hm : x ∈ openSegment ℝ c d := by
    rw [openSegment_eq_image_lineMap]; exact st.mem_image_Ioo
  refine ⟨x,⟨hab,?_,?_⟩,st⟩
  · intro e; subst x; exact xc (ha.2 hc hd hm).1.symm
  · intro e; subst x; exact xc (hb.2 hc hd hm).1.symm

end Bellman.Geometry
