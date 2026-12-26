import Bellman.SO2.S27.AtomicDirections
import Bellman.SO2.S28.ContactGeometry
import Mathlib.Data.List.FinRange

namespace Bellman.SO2.S27
open Set

/-- The supported contact labels inherit the vertex visit times of a shortest
extreme traversal, with equal times for points that coincide. -/
theorem atomic_contacts_chronological {xs : List ℂ} (A : S28.Anchors xs) {z : ℝ}
    (hz : z ∈ Ioo (0:ℝ) 1) (l q : ℝ)
    (hdirs : StrictMono (labelAngle (S28.theta z) (entryAngle z l) q))
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) :
    ∃ (pt : Fin 25 → ℂ) (order : List (Fin 25)),
      AtomicContacts z l q (cis A.angle) {x | x ∈ xs} pt ∧
      (∀ i, pt i ∈ xs) ∧
      CyclicEndRemoval (List.finRange 25) order ∧
      pt 24 = xs.get A.first ∧ pt 12 = xs.get A.middle ∧ pt 0 = xs.get A.last ∧
      order.idxOf 24 < order.idxOf 12 ∧ order.idxOf 12 < order.idxOf 0 ∧
      order.Pairwise (fun i j => xs.idxOf (pt i) ≤ xs.idxOf (pt j)) ∧
      chainLength (order.map pt) ≤ chainLength xs := by
  classical
  let α := labelAngle (S28.theta z) (entryAngle z l) q
  let ang (i : Fin 25) := A.angle+α i
  haveI : Nonempty (Fin xs.length) := ⟨A.first⟩
  have hex (i : Fin 25) := exists_maxAt (m := xs.length) xs.get (cis (ang i))
  choose other hOther using hex
  let idx (i : Fin 25) := if i = 24 then A.first else if i = 12 then A.middle else
    if i = 0 then A.last else other i
  have a0 : ang 0 = A.angle := by change A.angle+0 = _; rw [add_zero]
  have a12 : ang 12 = A.angle+Real.pi := rfl
  have a24 : ang 24 = A.angle+2*Real.pi := rfl
  have i0 : idx 0 = A.last := by simp [idx]
  have i12 : idx 12 = A.middle := by simp [idx]
  have i24 : idx 24 = A.first := by simp [idx]
  have hidx (i : Fin 25) : MaxAt xs.get (cis (ang i)) (idx i) := by
    by_cases hi : i = 24
    · rw [hi,i24,a24,cis_periodic]
      exact A.first_max
    · by_cases hj : i = 12
      · rw [hj,i12,a12,cis_add_pi]
        exact A.middle_max
      · by_cases hk : i = 0
        · rw [hk,i0,a0]
          exact A.last_max
        · simpa only [idx,hi,hj,hk,if_false] using hOther i
  let pt (i : Fin 25) := xs.get (idx i)
  have hpt0 : pt 0 = xs.get A.last := congrArg xs.get i0
  have hpt12 : pt 12 = xs.get A.middle := congrArg xs.get i12
  have hpt24 : pt 24 = xs.get A.first := congrArg xs.get i24
  have hp (i : Fin 25) : pt i ∈ xs := List.get_mem _ _
  have hs (i : Fin 25) : SupportsOn {x | x ∈ xs} (cis (ang i)) (pt i) := by
    intro y hy
    obtain ⟨j,rfl⟩ := List.get_of_mem hy
    exact hidx i j
  have hEq (i : Fin 25) : dot (cis (ang i)) (pt i) = support {x | x ∈ xs} (cis (ang i)) :=
    (dot_le_support (List.finite_toSet _).isCompact (hp i) _).antisymm (support_le ⟨pt i,hp i⟩ (hs i))
  have hcontact : AtomicContacts z l q (cis A.angle) {x | x ∈ xs} pt := by
    constructor
    · intro f i
      rw [direction_agrees_with_label hz, mul_comm,←cis_add]
      exact hEq (labelOf f i)
    · have hF := hEq 24
      have hT := hEq 0
      rw [a24,cis_periodic] at hF
      rw [a0] at hT
      exact hF.trans hT.symm
  let inner : List (Fin 25) := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
  have hLbl : (0:Fin 25)::(inner++[24]) = List.finRange 25 := by decide +kernel
  have hsort : (List.finRange 25).Pairwise (fun i j => ang i < ang j) :=
    (List.pairwise_lt_finRange 25).imp (fun h => add_lt_add_left (hdirs h) _)
  obtain ⟨order,hcy,bs,ho,hbs⟩ := cyclic_weak_marked_traversal
    (first := (0:Fin 25)) (last := 24) (inner := inner)
    hn he hmin pt ang a0 a24 (fun i _ => ⟨hp i,hs i⟩)
    (by rw [hLbl]; exact hsort) (by rw [hpt24,hpt0]; exact A.tangential_lt)
  rw [hLbl] at hcy hbs
  have hbs' : List.Forall₂ (fun ms x => ∀ i ∈ ms, pt i = x)
      bs (xs.filter (fun x => decide (∃ i ∈ List.finRange 25, pt i = x))) := by
    apply hbs.imp
    intro ms x h i hi
    have hf : i ∈ (List.finRange 25).filter (fun j => decide (pt j = x)) := h.mem_iff.mp hi
    exact of_decide_eq_true (List.mem_filter.mp hf).2
  obtain ⟨time,_,ht,htime,hL⟩ := chronological_mark_times pt hp hn List.filter_sublist hbs' ho
  have hsOrder : order.Pairwise (fun i j => xs.idxOf (pt i) ≤ xs.idxOf (pt j)) := by
    apply htime.imp
    intro i j hij
    rwa [← ht i,← ht j]
  have hm (i : Fin 25) : i ∈ order := hcy.perm.mem_iff.mpr (List.mem_finRange i)
  refine ⟨pt,order,hcontact,hp,hcy,hpt24,hpt12,hpt0,
    idxOf_lt_of_mark_time_lt hsOrder (hm 24) (hm 12) ?_,
    idxOf_lt_of_mark_time_lt hsOrder (hm 12) (hm 0) ?_,hsOrder,hL⟩
  · rw [hpt24,hpt12]
    simpa only [List.get_eq_getElem,List.idxOf_getElem hn] using A.first_lt_middle
  · rw [hpt12,hpt0]
    simpa only [List.get_eq_getElem,List.idxOf_getElem hn] using A.middle_lt_last

end Bellman.SO2.S27
