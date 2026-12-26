import Bellman.SO2.S28.ArcVisitBarriers

namespace Bellman.SO2.S27
open S28 (Slot)
open S29 (Mark)
open S29.Mark
open Set

/-- The weak chronological inequalities supplied by the ordered old contacts. -/
def coreInequalities : List (Option Mark × Option Mark) :=
  [(some r,some F),(some s,some F),(some M,some p),(some M,some q)]

private def barrierPair : Slot → Option Mark × Option Mark
  | .initialX | .firstHyp => (none,some F)
  | .initialE => (none,some M)
  | .terminalX | .terminalE | .thirdHyp => (some M,none)

/-- Forward chronology and at most one given weak inequality force a
comparison. Reversing a chronological comparison can force a tie. -/
def implied (order : List (Option Mark)) (a b : Option Mark) : Bool :=
  decide (order.idxOf a ≤ order.idxOf b) || coreInequalities.any (fun (u,v) =>
    decide (order.idxOf a ≤ order.idxOf u ∧ order.idxOf v ≤ order.idxOf b))

private def checkBarrier (slot : Slot) : Bool :=
  (cyclicEndRemovalOrders slot.cycle).all fun order =>
    !(decide (order.idxOf (some F) < order.idxOf (some M) ∧
      order.idxOf (some M) < order.idxOf (some T))) ||
    implied order (some M) (some F) || implied order (some T) (some M) ||
    implied order (barrierPair slot).1 (barrierPair slot).2

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checkBarrier_true (slot : Slot) : checkBarrier slot = true := by
  cases slot <;> decide +kernel

theorem time_le_of_idx {α : Type*} [BEq α] [LawfulBEq α] {order : List α}
    {time : α → ℕ} (ht : order.Pairwise (fun i j => time i ≤ time j))
    {a b : α} (ha : a ∈ order) (hb : b ∈ order) (hle : order.idxOf a ≤ order.idxOf b) :
    time a ≤ time b := by
  have h₁ := List.idxOf_lt_length ha
  have h₂ := List.idxOf_lt_length hb
  have eq (a : α) (h : order.idxOf a < order.length) : order[order.idxOf a] = a :=
    beq_iff_eq.mp (List.findIdx_getElem (p := (· == a)) (w := h))
  rcases eq_or_lt_of_le hle with he | hlt
  · have hh : order[order.idxOf a]'h₁ = order[order.idxOf b]'h₂ := by congr 1
    rw [eq a h₁,eq b h₂] at hh
    exact (congrArg time hh).le
  · have hh := List.pairwise_iff_getElem.mp ht _ _ h₁ h₂ hlt
    rwa [eq a h₁,eq b h₂] at hh

private theorem implied_sound {order : List (Option Mark)} {time : Option Mark → ℕ}
    (ht : order.Pairwise (fun i j => time i ≤ time j)) (hm : ∀ a, a ∈ order)
    (hc : ∀ p ∈ coreInequalities, time p.1 ≤ time p.2) {a b : Option Mark}
    (h : implied order a b = true) : time a ≤ time b := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact time_le_of_idx ht (hm _) (hm _) (of_decide_eq_true h)
  · obtain ⟨⟨u,v⟩,hmem,hpos⟩ := List.any_eq_true.mp h
    obtain ⟨hu,hv⟩ : order.idxOf a ≤ order.idxOf u ∧ order.idxOf v ≤ order.idxOf b :=
      of_decide_eq_true hpos
    exact (time_le_of_idx ht (hm a) (hm u) hu).trans
      ((hc _ hmem).trans (time_le_of_idx ht (hm v) (hm b) hv))

/-- Arc support barriers still hold when some old supporting normals touch
at the same visit. The input inequalities concern geometric visit times. -/
theorem weak_slot_barrier (slot : Slot) {order : List (Option Mark)}
    (ho : CyclicEndRemoval slot.cycle order) (time : Option Mark → ℕ)
    (ht : order.Pairwise (fun i j => time i ≤ time j))
    (hFM : time (some F) < time (some M)) (hMT : time (some M) < time (some T))
    (hc : ∀ p ∈ coreInequalities, time p.1 ≤ time p.2) :
    slot.barrier (time (some F)) (time (some M)) (time none) := by
  have hm (a : Option Mark) : a ∈ order := ho.perm.mem_iff.mpr (by
    cases slot <;> cases a with
    | none => decide
    | some a => cases a <;> decide)
  have hFm : order.idxOf (some F) < order.idxOf (some M) :=
    lt_of_not_ge (fun h => (not_le_of_gt hFM) (time_le_of_idx ht (hm _) (hm _) h))
  have hMt : order.idxOf (some M) < order.idxOf (some T) :=
    lt_of_not_ge (fun h => (not_le_of_gt hMT) (time_le_of_idx ht (hm _) (hm _) h))
  have h := List.all_eq_true.mp (checkBarrier_true slot) order ho.mem_orders
  simp only [show decide (order.idxOf (some F) < order.idxOf (some M) ∧
    order.idxOf (some M) < order.idxOf (some T)) = true from decide_eq_true ⟨hFm,hMt⟩,
    Bool.not_true,Bool.false_or,Bool.or_eq_true_iff] at h
  have hb : time (barrierPair slot).1 ≤ time (barrierPair slot).2 := by
    rcases h with (hf | hf) | hf
    · exact (not_le_of_gt hFM (implied_sound ht hm hc hf)).elim
    · exact (not_le_of_gt hMT (implied_sound ht hm hc hf)).elim
    · exact implied_sound ht hm hc hf
  cases slot <;> exact hb

end Bellman.SO2.S27
