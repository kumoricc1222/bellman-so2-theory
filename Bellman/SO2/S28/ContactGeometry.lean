import Bellman.SO2.MarkedChronology
import Bellman.SO2.S28.Anchors
import Bellman.SO2.S28.SlotDirections
import Bellman.SO2.S28.ForestForce

/-! Apply the weak-contact ordering theorem to the actual S28 forest
normals, with or without one arc contact inserted in its angular slot. -/

namespace Bellman.SO2.S28

open Set
open S29 (Mark)
open S29.Mark

def ContactAssignment {xs : List ℂ} (A : Anchors xs) (z : ℝ) (pt : Mark → ℂ) : Prop :=
  pt F = xs.get A.first ∧ pt M = xs.get A.middle ∧ pt T = xs.get A.last ∧
  ∀ m, pt m ∈ xs ∧ SupportsOn {x | x ∈ xs}
    (markDirection (legA z) (legB z) m * cis A.angle) (pt m)

theorem exists_contact_assignment {xs : List ℂ} (A : Anchors xs) (z : ℝ) :
    ∃ pt, ContactAssignment A z pt := by
  haveI : Nonempty (Fin xs.length) := ⟨A.first⟩
  have hex (m : Mark) : ∃ i, MaxAt xs.get
    (markDirection (legA z) (legB z) m * cis A.angle) i :=
    exists_maxAt xs.get _
  let idx (m : Mark) : Fin xs.length :=
    match m with
    | F => A.first
    | M => A.middle
    | T => A.last
    | m => Classical.choose (hex m)
  have hi (m : Mark) : MaxAt xs.get
      (markDirection (legA z) (legB z) m * cis A.angle) (idx m) := by
    cases m
    · simpa only [idx,markDirection,one_mul] using A.last_max
    · exact Classical.choose_spec (hex p)
    · exact Classical.choose_spec (hex q)
    · simpa only [idx,markDirection,neg_mul,one_mul] using A.middle_max
    · exact Classical.choose_spec (hex r)
    · exact Classical.choose_spec (hex s)
    · simpa only [idx,markDirection,one_mul] using A.first_max
  refine ⟨fun m => xs.get (idx m),rfl,rfl,rfl,fun m => ⟨List.get_mem _ _,?_⟩⟩
  intro x hx
  obtain ⟨j,rfl⟩ := List.get_of_mem hx
  exact hi m j

theorem ContactAssignment.contacts {xs : List ℂ} {A : Anchors xs} {z : ℝ} {pt : Mark → ℂ}
    (h : ContactAssignment A z pt) :
    S29.Contacts (legA z) (legB z) {x | x ∈ xs} (cis A.angle) pt := by
  have hval (m : Mark) :
      dot (markDirection (legA z) (legB z) m * cis A.angle) (pt m) =
        support {x | x ∈ xs} (markDirection (legA z) (legB z) m * cis A.angle) := by
    have hkt : IsCompact {x | x ∈ xs} := (List.finite_toSet _).isCompact
    exact le_antisymm (dot_le_support hkt (h.2.2.2 m).1 _)
      (support_le ⟨pt m,(h.2.2.2 m).1⟩ (h.2.2.2 m).2)
  constructor <;> first
    | simpa only [markDirection, one_mul] using hval F
    | simpa only [markDirection, one_mul] using hval T
    | simpa only [markDirection, neg_mul, one_mul] using hval M
    | simpa only [markDirection, neg_mul] using hval p
    | exact hval q
    | exact hval r
    | simpa only [markDirection,neg_mul] using hval s

private theorem chronology_from_marked_blocks {α : Type*} {xs : List ℂ} {labels order : List α}
    (pt : α → ℂ) (hm : ∀ i, pt i ∈ xs) (hn : xs.Nodup)
    (h : ∃ bs : List (List α), order = bs.flatten ∧
      List.Forall₂ (fun ms x => ms.Perm (labels.filter (fun i => decide (pt i = x))))
        bs (xs.filter (fun x => decide (∃ i ∈ labels, pt i = x)))) :
    order.Pairwise (fun i j => xs.idxOf (pt i) ≤ xs.idxOf (pt j)) ∧
    chainLength (order.map pt) ≤ chainLength xs := by
  obtain ⟨bs,ho,hbs⟩ := h
  have hbs' : List.Forall₂ (fun ms x => ∀ i ∈ ms, pt i = x)
      bs (xs.filter (fun x => decide (∃ i ∈ labels, pt i = x))) := by
    apply hbs.imp
    intro ms x ph i hi
    have hf : i ∈ labels.filter (fun j => decide (pt j = x)) := ph.mem_iff.mp hi
    exact of_decide_eq_true (List.mem_filter.mp hf).2
  obtain ⟨time,_,ht,hs,hL⟩ := chronological_mark_times pt hm hn List.filter_sublist hbs' ho
  refine ⟨hs.imp (fun {i j} h => ?_),hL⟩
  rw [← ht i,← ht j]
  exact h

theorem base_contacts_chronological {xs : List ℂ} {A : Anchors xs} {z : ℝ} (hz : z ∈ parameterBand)
    {pt : Mark → ℂ} (hp : ContactAssignment A z pt)
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) :
    ∃ order : List Mark, CyclicEndRemoval S29.cycle order ∧
      order.idxOf F < order.idxOf M ∧ order.idxOf M < order.idxOf T ∧
      order.Pairwise (fun i j => xs.idxOf (pt i) ≤ xs.idxOf (pt j)) ∧
      chainLength (order.map pt) ≤ chainLength xs := by
  let ang (m : Mark) := A.angle + markAngle (Real.arcsin (legB z)) m
  have hsort : S29.cycle.Pairwise (fun i j => ang i < ang j) :=
    (mark_directions_sorted (branch_theta_bounds hz)).imp (fun h => add_lt_add_left h _)
  have hm (m : Mark) : pt m ∈ xs ∧ SupportsOn {x | x ∈ xs} (cis (ang m)) (pt m) := by
    simpa only [ang,markDirection_eq hz m, cis_add,mul_comm (cis A.angle)] using hp.2.2.2 m
  obtain ⟨order,hcy,hbs⟩ := cyclic_weak_marked_traversal
    (first := T) (last := F) (inner := [p,q,M,r,s]) hn he hmin pt ang
    (by simp [ang,markAngle]) rfl (fun m _ => hm m) hsort
    (by rw [hp.1,hp.2.2.1]; exact A.tangential_lt)
  obtain ⟨hs,hL⟩ := chronology_from_marked_blocks pt (fun m => (hm m).1) hn hbs
  have hF : F ∈ order := hcy.perm.mem_iff.mpr (by decide : F ∈ S29.cycle)
  have hM : M ∈ order := hcy.perm.mem_iff.mpr (by decide : M ∈ S29.cycle)
  have hT : T ∈ order := hcy.perm.mem_iff.mpr (by decide : T ∈ S29.cycle)
  refine ⟨order,hcy,idxOf_lt_of_mark_time_lt hs hF hM ?_,
    idxOf_lt_of_mark_time_lt hs hM hT ?_,hs,hL⟩
  · rw [hp.1,hp.2.1]
    simpa only [List.get_eq_getElem,List.idxOf_getElem hn] using A.first_lt_middle
  · rw [hp.2.1,hp.2.2.1]
    simpa only [List.get_eq_getElem,List.idxOf_getElem hn] using A.middle_lt_last

def Slot.interior (slot : Slot) : List (Option Mark) := slot.cycle.dropLast.tail

private theorem Slot.cycle_eq (slot : Slot) : slot.cycle = some T::(slot.interior++[some F]) := by
  cases slot <;> rfl

/-- The actual arc contact, including any tie of its support, can be
inserted with the old labels while preserving weak chronological order. -/
theorem inserted_contact_chronological {xs : List ℂ} {A : Anchors xs} {z α : ℝ}
    (hz : z ∈ parameterBand) (hα : α ∈ Ioo (-Real.arcsin (legB z)) 0)
    {pt : Mark → ℂ} (hp : ContactAssignment A z pt)
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    (slot : Slot) {x : ℂ} (hx : x ∈ xs)
    (hxmax : SupportsOn {y | y ∈ xs} (cis (A.angle + slot.angle (Real.arcsin (legB z)) α)) x) :
    let P : Option Mark → ℂ := fun m => m.elim x pt
    ∃ order : List (Option Mark), CyclicEndRemoval slot.cycle order ∧
      order.Pairwise (fun i j => xs.idxOf (P i) ≤ xs.idxOf (P j)) ∧
      chainLength (order.map P) ≤ chainLength xs := by
  let ang (m : Option Mark) := A.angle + slot.tagAngle (Real.arcsin (legB z)) α m
  let P : Option Mark → ℂ := fun m => m.elim x pt
  have hsort : slot.cycle.Pairwise (fun i j => ang i < ang j) :=
    (slot_directions_sorted slot (branch_theta_bounds hz) hα).imp (fun h => add_lt_add_left h _)
  have hm (m : Option Mark) : P m ∈ xs ∧ SupportsOn {x | x ∈ xs} (cis (ang m)) (P m) := by
    cases m with
    | none => exact ⟨hx,hxmax⟩
    | some m =>
      simpa only [P,Option.elim,ang,Slot.tagAngle,markDirection_eq hz m,cis_add,
        mul_comm (cis A.angle)] using hp.2.2.2 m
  have h := cyclic_weak_marked_traversal (first := some T) (last := some F) (inner := slot.interior)
    hn he hmin P ang (by simp [ang,Slot.tagAngle,markAngle]) rfl (fun m _ => hm m)
    (by rwa [← slot.cycle_eq]) (by
      change dot (Complex.I*cis A.angle) (pt F) < dot (Complex.I*cis A.angle) (pt T)
      rw [hp.1,hp.2.2.1]
      exact A.tangential_lt)
  dsimp only at h
  rw [← slot.cycle_eq] at h
  obtain ⟨order,hcy,hbs⟩ := h
  exact ⟨order,hcy,chronology_from_marked_blocks P (fun m => (hm m).1) hn hbs⟩

end Bellman.SO2.S28
