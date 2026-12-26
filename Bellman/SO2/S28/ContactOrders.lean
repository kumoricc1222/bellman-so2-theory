import Bellman.SO2.BoundaryOrder
import Bellman.SO2.S29.Force

/-! The six placements of an inserted arc contact in the S28 A orders. -/

namespace Bellman.SO2.S28

open S29 (Mark)
open S29.Mark

def aOrders : List (List Mark) :=
  [[r,s,F,M,T,p,q], [r,s,F,M,T,q,p], [r,s,F,M,q,T,p], [r,s,F,M,q,p,T],
   [s,r,F,M,T,p,q], [s,r,F,M,T,q,p], [s,r,F,M,q,T,p], [s,r,F,M,q,p,T]]

def bOrders : List (List Mark) :=
  [[s,F,r,M,T,p,q], [s,F,r,M,T,q,p], [F,s,r,M,T,p,q], [F,s,r,M,T,q,p]]

def cOrders : List (List Mark) :=
  [[s,F,r,M,q,T,p], [s,F,r,M,q,p,T], [F,s,r,M,q,T,p], [F,s,r,M,q,p,T]]

inductive Slot where
  | initialX | initialE | firstHyp | terminalX | terminalE | thirdHyp
  deriving DecidableEq

def Slot.cycle : Slot → List (Option Mark)
  | .initialX => [T,p,q,M,r,none,s,F]
  | .initialE => [T,p,q,M,none,r,s,F]
  | .firstHyp => [T,p,q,M,r,s,none,F]
  | .terminalX => [T,p,none,q,M,r,s,F]
  | .terminalE => [T,none,p,q,M,r,s,F]
  | .thirdHyp => [T,p,q,none,M,r,s,F]

def Slot.timeCondition (order : List (Option Mark)) : Slot → Prop
  | .initialX | .firstHyp => order.idxOf none < order.idxOf (some F)
  | .initialE => order.idxOf none < order.idxOf (some M)
  | .terminalX | .terminalE | .thirdHyp => order.idxOf (some M) < order.idxOf none

def Slot.accepts (order : List (Option Mark)) : Slot → Bool
  | .initialX | .firstHyp => decide (order.idxOf none < order.idxOf (some F))
  | .initialE => decide (order.idxOf none < order.idxOf (some M))
  | .terminalX | .terminalE | .thirdHyp => decide (order.idxOf (some M) < order.idxOf none)

theorem Slot.accepts_iff {slot : Slot} {order : List (Option Mark)} :
    slot.accepts order = true ↔ slot.timeCondition order := by cases slot <;> simp [Slot.accepts, Slot.timeCondition]

private def checkSlot (slot : Slot) : Bool :=
  (cyclicEndRemovalOrders slot.cycle).all
    (fun order => !aOrders.contains (order.filterMap id) || slot.accepts order)

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem checkSlot_true (slot : Slot) : checkSlot slot = true := by
  cases slot <;> decide +kernel

/-- The 16 cyclic end-removal orders with the three ordered anchor marks. -/
theorem anchor_order_classes {order : List Mark} (h : CyclicEndRemoval S29.cycle order)
    (h₁ : order.idxOf F < order.idxOf M) (h₂ : order.idxOf M < order.idxOf T) :
    order ∈ aOrders ++ bOrders ++ cOrders := by
  have hCheck : (cyclicEndRemovalOrders S29.cycle).all (fun o =>
      !(decide (o.idxOf F < o.idxOf M ∧ o.idxOf M < o.idxOf T)) ||
      (aOrders ++ bOrders ++ cOrders).contains o) = true := by decide +kernel
  have ho := List.all_eq_true.mp hCheck order h.mem_orders
  have hft : decide (order.idxOf F < order.idxOf M ∧ order.idxOf M < order.idxOf T) = true :=
    decide_eq_true ⟨h₁,h₂⟩
  simpa only [hft, Bool.not_true, Bool.false_or, List.contains_iff_mem] using ho

/-- The support inserted in any of the six slots lies on the stated side of its barrier. -/
theorem inserted_time {slot : Slot} {order : List (Option Mark)}
    (h : CyclicEndRemoval slot.cycle order) (ha : order.filterMap id ∈ aOrders) :
    slot.timeCondition order := by
  have ho := List.all_eq_true.mp (checkSlot_true slot) order h.mem_orders
  have ha' : aOrders.contains (order.filterMap id) = true := List.contains_iff_mem.2 ha
  rw [ha', Bool.not_true, Bool.false_or] at ho
  exact Slot.accepts_iff.1 ho

end Bellman.SO2.S28
