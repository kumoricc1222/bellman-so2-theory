import Bellman.SO2.S27.AtomicDirections
import Bellman.SO2.S28.ContactGeometry
import Mathlib.Data.List.FinRange
import Bellman.SO2.S27.GateFirstInterval

namespace Bellman.SO2.S27
open Set

open FiniteGateFirstCell (alphabet19)

/-- At the collapsed arc the six adjacent duplicate labels use a common
support point. The representatives retain their original labels. -/
def collapse (i : Fin 25) : Fin 25 :=
  if i = 1 ∨ i = 6 ∨ i = 10 ∨ i = 13 ∨ i = 18 ∨ i = 22 then i+1 else i

def collapsedBlock (r : Fin 25) : List (Fin 25) :=
  (List.finRange 25).filter (fun i => decide (collapse i = r))

private theorem blocks_flat : alphabet19.flatMap collapsedBlock = List.finRange 25 := by decide +kernel

private theorem collapse_fixed (i : Fin 25) (h : i ∈ alphabet19) : collapse i = i := by
  fin_cases i <;> first | rfl | exact False.elim ((by decide : ¬ _ ∈ alphabet19) h)

private theorem collapse_angle (θ t : ℝ) (i : Fin 25) :
    labelAngle θ t t (collapse i) = labelAngle θ t t i := by
  fin_cases i <;> rfl

private theorem endpoint_alphabet_sorted : alphabet19.Pairwise
    (fun i j => labelAngle (Real.pi/6) (-Real.pi/12) (-Real.pi/12) i <
      labelAngle (Real.pi/6) (-Real.pi/12) (-Real.pi/12) j) := by
  simp [alphabet19,labelAngle,List.pairwise_cons]
  repeat' (first | apply And.intro | linarith only [Real.pi_pos])

private theorem rel_mem_left {α β : Type*} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) (a : α) (ha : a ∈ as) : ∃ b ∈ bs, R a b := by
  induction h with
  | nil => simp at ha
  | @cons x y xs ys hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨y,List.mem_cons_self,hr⟩
    · obtain ⟨b,hb,hrel⟩ := ih ha
      exact ⟨b,List.mem_cons_of_mem y hb,hrel⟩

private theorem collapse_twice (i : Fin 25) : collapse (collapse i) = collapse i := by
  fin_cases i <;> rfl

private theorem blocks_sorted {order : List (Fin 25)} {bs : List (List (Fin 25))}
    (pt : Fin 25 → ℕ)
    (ht : order.Pairwise (fun i j => pt i ≤ pt j))
    (hb : List.Forall₂ (fun ms i => ∀ j ∈ ms, pt j = pt i) bs order) :
    bs.flatten.Pairwise (fun i j => pt i ≤ pt j) := by
  induction hb with
  | nil => simp
  | @cons ms i bs order he hb ih =>
    rw [List.pairwise_cons] at ht
    rw [List.flatten_cons,List.pairwise_append]
    refine ⟨List.pairwise_iff_getElem.mpr (fun j k hj hk _ => by
      rw [he _ (List.getElem_mem hj),he _ (List.getElem_mem hk)]),ih ht.2,?_⟩
    intro a ha b hb'
    obtain ⟨grp,hgrp,hbGrp⟩ := List.mem_flatten.mp hb'
    obtain ⟨r,hr,heq⟩ := rel_mem_left hb grp hgrp
    rw [he a ha,heq b hbGrp]
    exact ht.1 r hr

/-- Recover the full label chronology at 30 degrees by expanding the six
coincident pairs at their common geometric visit times. -/
theorem collapsed_contacts_chronological {xs : List ℂ} (A : S28.Anchors xs)
    (z : Icc (1/4 : ℝ) S28.e27) (hz0 : (z:ℝ) = 1/4)
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) :
    let l := (branchAngles z).1
    let q := (branchAngles z).2
    ∃ (pt : Fin 25 → ℂ) (order : List (Fin 25)),
      AtomicContacts z l q (cis A.angle) {x | x ∈ xs} pt ∧
      (∀ i, pt i ∈ xs) ∧
      CyclicEndRemoval (List.finRange 25) order ∧
      pt 24 = xs.get A.first ∧ pt 12 = xs.get A.middle ∧ pt 0 = xs.get A.last ∧
      order.idxOf 24 < order.idxOf 12 ∧ order.idxOf 12 < order.idxOf 0 ∧
      order.Pairwise (fun i j => xs.idxOf (pt i) ≤ xs.idxOf (pt j)) := by
  classical
  intro l q
  have hz : (z:ℝ) ∈ Ioo 0 1 := by rw [hz0]; norm_num
  obtain ⟨hl,hq⟩ := branch_angles_at_left z hz0
  have hb : legB z = 1/2 := by rw [legB,hz0,show (1/4:ℝ)=(1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hθ : S28.theta z = Real.pi/6 := by
    rw [S28.theta,hb,← Real.sin_pi_div_six,Real.arcsin_sin] <;> linarith only [Real.pi_pos]
  have hpq : entryAngle z l = q := by
    change -2*S28.theta z-(branchAngles z).1 = (branchAngles z).2
    rw [hθ,hl,hq]; ring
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
  let pt (i : Fin 25) := xs.get (idx (collapse i))
  have hpt0 : pt 0 = xs.get A.last := congrArg xs.get i0
  have hpt12 : pt 12 = xs.get A.middle := congrArg xs.get i12
  have hpt24 : pt 24 = xs.get A.first := congrArg xs.get i24
  have hp (i : Fin 25) : pt i ∈ xs := List.get_mem _ _
  have hs (i : Fin 25) : SupportsOn {x | x ∈ xs} (cis (ang i)) (pt i) := by
    intro y hy
    obtain ⟨j,rfl⟩ := List.get_of_mem hy
    have h : ang (collapse i) = ang i := by simp [ang,α,hpq,collapse_angle]
    rw [← h]
    exact hidx (collapse i) j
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
  let inner : List (Fin 25) := [2,3,4,5,7,8,9,11,12,14,15,16,17,19,20,21,23]
  have hLbl : (0:Fin 25)::(inner++[24]) = alphabet19 := by decide +kernel
  have hsort : alphabet19.Pairwise (fun i j => ang i < ang j) := by
    have ht : q = -Real.pi/12 := hq
    apply List.Pairwise.imp _ endpoint_alphabet_sorted
    intro i j h
    simpa only [ang,α,hpq,hθ,ht] using add_lt_add_left h A.angle
  obtain ⟨small,hcy,bs,ho,hbs⟩ := cyclic_weak_marked_traversal
    (first := (0:Fin 25)) (last := 24) (inner := inner)
    hn he hmin pt ang a0 a24 (fun i _ => ⟨hp i,hs i⟩)
    (by rw [hLbl]; exact hsort) (by rw [hpt24,hpt0]; exact A.tangential_lt)
  rw [hLbl] at hcy hbs
  have hbs' : List.Forall₂ (fun ms x => ∀ i ∈ ms, pt i = x)
      bs (xs.filter (fun x => decide (∃ i ∈ alphabet19, pt i = x))) := by
    apply hbs.imp
    intro ms x h i hi
    exact of_decide_eq_true (List.mem_filter.mp (h.mem_iff.mp hi)).2
  obtain ⟨time,_,ht,htime,_⟩ := chronological_mark_times pt hp hn List.filter_sublist hbs' ho
  have hsOrder : small.Pairwise (fun i j => xs.idxOf (pt i) ≤ xs.idxOf (pt j)) := by
    apply htime.imp
    intro i j hij
    rwa [← ht i,← ht j]
  have hm (i : Fin 25) (hi : i ∈ small) : i ∈ alphabet19 := hcy.perm.mem_iff.mp hi
  obtain ⟨large,hlg,hfull⟩ := hcy.expand_blocks collapsedBlock (fun i hi hnil => by
    have hh : i ∈ collapsedBlock i := List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (collapse_fixed i (hm i hi))⟩
    simp [hnil] at hh)
  rw [blocks_flat] at hfull
  have hlg' : List.Forall₂ (fun ms i => ∀ j ∈ ms, xs.idxOf (pt j) = xs.idxOf (pt i)) large small := by
    apply hlg.imp
    intro ms i hperm j hj
    have hji : collapse j = i := of_decide_eq_true (List.mem_filter.mp (hperm.mem_iff.mp hj)).2
    have hfix : collapse i = i := by rw [← hji,collapse_twice]
    simp only [pt,hji,hfix]
  have hsOrder' := blocks_sorted (fun i => xs.idxOf (pt i)) hsOrder hlg'
  have hw (i : Fin 25) : i ∈ large.flatten := hfull.perm.mem_iff.mpr (List.mem_finRange i)
  refine ⟨pt,large.flatten,hcontact,hp,hfull,hpt24,hpt12,hpt0,
    idxOf_lt_of_mark_time_lt hsOrder' (hw 24) (hw 12) ?_,
    idxOf_lt_of_mark_time_lt hsOrder' (hw 12) (hw 0) ?_,hsOrder'⟩
  · rw [hpt24,hpt12]
    simpa only [List.get_eq_getElem,List.idxOf_getElem hn] using A.first_lt_middle
  · rw [hpt12,hpt0]
    simpa only [List.get_eq_getElem,List.idxOf_getElem hn] using A.middle_lt_last

end Bellman.SO2.S27
