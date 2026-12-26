import Bellman.SO2.S27.OrderedTrace
import Bellman.SO2.S27.AtomicDirections
import Bellman.SO2.S27.WeakBarriers

namespace Bellman.SO2.S27
open Set
open S28 (Slot Anchors)
open S29 (Mark)
open S29.Mark

/-- Locations of the seven old contacts in the full angular boundary. -/
def baseLabel : Mark → Fin 25
  | T => 0
  | p => 3
  | q => 8
  | M => 12
  | r => 15
  | s => 20
  | F => 24

inductive Corner where
  | H | U | J | W
  deriving DecidableEq

def Corner.label : Corner → Fin 25
  | .H => 21
  | .U => 17
  | .J => 9
  | .W => 5

def Corner.slot : Corner → Slot
  | .H => .firstHyp
  | .U => .initialX
  | .J => .thirdHyp
  | .W => .terminalX

private def projectTag (i : Fin 25) : Option Mark :=
  if i = 0 then some T else if i = 3 then some p else if i = 8 then some q else
  if i = 12 then some M else if i = 15 then some r else if i = 20 then some s else
  if i = 24 then some F else none

private def Corner.keep (c : Corner) (i : Fin 25) : Bool :=
  (projectTag i).isSome || decide (i = c.label)

private theorem Corner.cycle_eq (c : Corner) :
    ((List.finRange 25).filter c.keep).map projectTag = c.slot.cycle := by
  cases c <;> decide +kernel

private theorem Corner.decode_eq (c : Corner) (i : Fin 25) (h : c.keep i = true) :
    (projectTag i).elim c.label baseLabel = i := by
  cases c <;> fin_cases i <;> first | rfl | exact False.elim ((by decide : _ ≠ true) h)

private theorem core_time (visit : Fin 25 → ℕ) (t : Option Mark → ℕ)
    (hdef : ∀ u, t (some u) = visit (baseLabel u))
    (h : visit 15 ≤ visit 24 ∧ visit 20 ≤ visit 24 ∧ visit 12 ≤ visit 3 ∧ visit 12 ≤ visit 8) :
    ∀ pair ∈ coreInequalities, t pair.1 ≤ t pair.2 := by
  intro pr hp
  simp only [coreInequalities,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp | hp | hp | hp
  · rw [hp]; simpa only [hdef,baseLabel] using h.1
  · rw [hp]; simpa only [hdef,baseLabel] using h.2.1
  · rw [hp]; simpa only [hdef,baseLabel] using h.2.2.1
  · rw [hp]; simpa only [hdef,baseLabel] using h.2.2.2

/-- The four extra corner contacts occupy the same weak time windows as
the corresponding arc normals. -/
theorem corner_barrier (c : Corner) {order : List (Fin 25)}
    (hcy : CyclicEndRemoval (List.finRange 25) order) (visit : Fin 25 → ℕ)
    (ht : order.Pairwise (fun a b => visit a ≤ visit b))
    (hFM : visit 24 < visit 12) (hMT : visit 12 < visit 0)
    (hcore : visit 15 ≤ visit 24 ∧ visit 20 ≤ visit 24 ∧ visit 12 ≤ visit 3 ∧ visit 12 ≤ visit 8) :
    c.slot.barrier (visit 24) (visit 12) (visit c.label) := by
  let X := order.filter c.keep
  have hX : X ≠ [] := by
    have h : (24:Fin 25) ∈ X := List.mem_filter.mpr
      ⟨hcy.perm.mem_iff.mpr (List.mem_finRange _),by cases c <;> decide⟩
    intro he; simp [he] at h
  have ho := (hcy.restrict c.keep hX).map projectTag
  rw [c.cycle_eq] at ho
  let time (a : Option Mark) := visit (a.elim c.label baseLabel)
  have ht' := ht.sublist (List.filter_sublist (p := c.keep))
  have hpair : (X.map projectTag).Pairwise (fun a b => time a ≤ time b) := by
    rw [List.pairwise_map]
    apply ht'.imp_of_mem
    intro a b ha hb ht
    have hea := c.decode_eq a (List.mem_filter.mp ha).2
    have heb := c.decode_eq b (List.mem_filter.mp hb).2
    simpa only [time,hea,heb] using ht
  exact weak_slot_barrier c.slot ho time hpair hFM hMT (core_time visit time (fun _ => rfl) hcore)

private theorem old_support {xs : List ℂ} (A : Anchors xs) {z l q : ℝ}
    (hz : z ∈ Ioo 0 1) {pt : Fin 25 → ℂ}
    (hpt : AtomicContacts z l q (cis A.angle) {x | x ∈ xs} pt)
    (hF : pt 24 = xs.get A.first) (i : Mark) :
    SupportsOn {x | x ∈ xs} (cis (A.angle+S28.markAngle (S28.theta z) i)) (pt (baseLabel i)) := by
  have hc : IsCompact {x | x ∈ xs} := (List.finite_toSet xs).isCompact
  have hf (f : Fin 10) (j : Fin 3) :
      SupportsOn {x | x ∈ xs}
        (cis (A.angle+labelAngle (S28.theta z) (entryAngle z l) q (labelOf f j))) (pt (labelOf f j)) := by
    have hh := hpt.1 f j
    rw [direction_agrees_with_label hz,mul_comm,← cis_add] at hh
    intro x hx
    exact (dot_le_support hc hx _).trans_eq hh.symm
  cases i
  · exact hf 0 0
  · exact hf 1 2
  · exact hf 0 1
  · exact hf 1 0
  · exact hf 0 2
  · exact hf 1 1
  · rw [S28.markAngle,cis_periodic,baseLabel,hF]
    intro x hx
    obtain ⟨j,rfl⟩ := List.get_of_mem hx
    exact A.first_max j

/-- Insert any actual support for an interior arc normal. The four old
inequalities are sufficient even if old contacts coincide on the boundary. -/
theorem actual_weak_arc_barrier {xs : List ℂ} (A : Anchors xs) {z l q α : ℝ}
    (hz : z ∈ Ioo 0 1) (hθ : S28.theta z ∈ Ioo 0 (Real.pi/4))
    (hα : α ∈ Ioo (-S28.theta z) 0) {pt : Fin 25 → ℂ}
    (hpt : AtomicContacts z l q (cis A.angle) {x | x ∈ xs} pt)
    (hmem : ∀ i, pt i ∈ xs) (hF : pt 24 = xs.get A.first)
    (hM : pt 12 = xs.get A.middle) (hT : pt 0 = xs.get A.last)
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    (hcore : let v := fun i => xs.idxOf (pt i)
      v 15 ≤ v 24 ∧ v 20 ≤ v 24 ∧ v 12 ≤ v 3 ∧ v 12 ≤ v 8)
    (slot : Slot) {x : ℂ} (hx : x ∈ xs)
    (hxs : SupportsOn {y | y ∈ xs} (cis (A.angle+slot.angle (S28.theta z) α)) x) :
    slot.barrier A.first.val A.middle.val (xs.idxOf x) := by
  classical
  let ang (o : Option Mark) := A.angle+slot.tagAngle (S28.theta z) α o
  let P (o : Option Mark) : ℂ := o.elim x (pt ∘ baseLabel)
  have hcycle : slot.cycle = some T::(slot.interior++[some F]) := by cases slot <;> rfl
  have hm (o : Option Mark) : P o ∈ xs ∧ SupportsOn {x | x ∈ xs} (cis (ang o)) (P o) := by
    cases o with
    | none => exact ⟨hx,hxs⟩
    | some o => exact ⟨hmem _,old_support A hz hpt hF o⟩
  have hsort := (S28.slot_directions_sorted slot hθ hα).imp (fun h => add_lt_add_left h A.angle)
  obtain ⟨order,hcy,bs,ho,hbs⟩ := cyclic_weak_marked_traversal (first := some T) (last := some F)
    (inner := slot.interior) hn he hmin P ang (by simp [ang,S28.Slot.tagAngle,S28.markAngle]) rfl
    (fun m _ => hm m) (hcycle ▸ hsort) (by
      change dot (Complex.I*cis A.angle) (pt 24) < dot (Complex.I*cis A.angle) (pt 0)
      rw [hF,hT]; exact A.tangential_lt)
  rw [← hcycle] at hcy hbs
  have hbs' : List.Forall₂ (fun ms x => ∀ i ∈ ms, P i = x)
      bs (xs.filter (fun x => decide (∃ i ∈ slot.cycle, P i = x))) := by
    apply hbs.imp
    intro ms x h i hi
    exact of_decide_eq_true (List.mem_filter.mp (h.mem_iff.mp hi)).2
  obtain ⟨_,_,ht,htime,_⟩ := chronological_mark_times P (fun o => (hm o).1) hn List.filter_sublist hbs' ho
  let time (o : Option Mark) := xs.idxOf (P o)
  have ht' : order.Pairwise (fun i j => time i ≤ time j) := by
    apply htime.imp
    intro a b hh
    simpa only [time,←ht a,←ht b] using hh
  have heF : time (some F) = A.first.val := by
    change xs.idxOf (pt 24) = _; rw [hF,List.get_eq_getElem,List.idxOf_getElem hn]
  have heM : time (some M) = A.middle.val := by
    change xs.idxOf (pt 12) = _; rw [hM,List.get_eq_getElem,List.idxOf_getElem hn]
  have heT : time (some T) = A.last.val := by
    change xs.idxOf (pt 0) = _; rw [hT,List.get_eq_getElem,List.idxOf_getElem hn]
  have hb := weak_slot_barrier slot hcy time ht'
    (by simpa only [heF,heM] using A.first_lt_middle)
    (by simpa only [heM,heT] using A.middle_lt_last)
    (core_time (fun i => xs.idxOf (pt i)) time (fun _ => rfl) hcore)
  rw [heF,heM] at hb
  exact hb

end Bellman.SO2.S27
