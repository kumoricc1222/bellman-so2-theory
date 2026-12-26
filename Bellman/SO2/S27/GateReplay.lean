import Bellman.SO2.S27.FiniteGate
import Lean.Elab.Tactic
import Lean.Meta.Tactic.AuxLemma

namespace Bellman.SO2.S27

open ComplexInterval

private def replayZero : ComplexInterval := ofReal (GridInterval.point 0)

private def weightedChoices (B : ForestBoxes) (g : Gate) (f : Fin 10) : Array ComplexInterval :=
  let w := GridInterval.point (g.weight f)
  let d := B.vector f
  #[replayZero.smul w, (d 2).smul w, (d 1).smul w, (d 0).neg.smul w,
    (d 0).smul w, (d 1).neg.smul w, (d 2).neg.smul w, replayZero.smul w]

def Gate.cachedChoices (B : ForestBoxes) (g : Gate) : Array (Array ComplexInterval) :=
  Array.ofFn fun f : Fin 10 => weightedChoices B g f

private def choose (choices : Array ComplexInterval) (a b c : Bool) : ComplexInterval :=
  choices[(if a then 4 else 0)+(if b then 2 else 0)+(if c then 1 else 0)]?.getD replayZero

def Gate.cachedCut (choices : Array (Array ComplexInterval)) (split : ℚ) (mask : ℕ) :
    ComplexInterval :=
  let splitLoad := if mask.testBit 24 then
      if mask.testBit 0 then replayZero else ofReal (GridInterval.point split)
    else if mask.testBit 0 then ofReal (GridInterval.point (-split)) else replayZero
  (sumBoxes ((List.finRange 10).map fun f =>
    choose (choices[f.val]?.getD #[]) (visitBit mask f 0) (visitBit mask f 1)
      (visitBit mask f 2))).add splitLoad

set_option maxHeartbeats 1000000 in
theorem Gate.cut_eq_cached (B : ForestBoxes) (g : Gate) (mask : ℕ) :
    B.cut mask g.weight g.split = Gate.cachedCut (g.cachedChoices B) g.split mask := by
  unfold ForestBoxes.cut cachedCut
  let load := if mask.testBit 24 then
      if mask.testBit 0 then replayZero else ofReal (GridInterval.point g.split)
    else if mask.testBit 0 then ofReal (GridInterval.point (-g.split)) else replayZero
  refine congrArg (fun xs : List ComplexInterval => (sumBoxes xs).add load) ?_
  apply List.map_congr_left
  intro f _
  have hf : f.val < (g.cachedChoices B).size := by simp [cachedChoices]
  rw [Array.getElem?_eq_getElem hf]
  simp only [Option.getD_some, cachedChoices, Array.getElem_ofFn]
  generalize visitBit mask f 0 = a
  generalize visitBit mask f 1 = b
  generalize visitBit mask f 2 = c
  cases a <;> cases b <;> cases c <;> rfl

def Gate.cachedCheck (g : Gate) (m : ℚ) (choices : Array (Array ComplexInterval)) : Bool :=
  (List.finRange 10).all (fun f => decide (0 ≤ g.weight f)) &&
    decide (m < g.mass) &&
    g.masks.all (fun mask => unitBox (Gate.cachedCut choices g.split mask))

theorem Gate.check_eq_cached (B : ForestBoxes) (m : ℚ) (g : Gate) :
    g.check B m = g.cachedCheck m (g.cachedChoices B) := by
  simp only [Gate.check, Gate.cachedCheck, Gate.cut_eq_cached]

def checkGates (B : ForestBoxes) (m : ℚ) (gates : List Gate) : Bool :=
  gates.all fun g => g.check B m

private theorem replayNil (B : ForestBoxes) (m : ℚ) : checkGates B m [] = true := rfl

private theorem replayCons (B : ForestBoxes) (m : ℚ) (g : Gate) (gs : List Gate)
    (cs : Array (Array ComplexInterval)) (hcs : g.cachedChoices B = cs)
    (head : g.cachedCheck m cs = true) (tail : checkGates B m gs = true) :
    checkGates B m (g::gs) = true := by
  have h : g.check B m = true := by rw [Gate.check_eq_cached, hcs, head]
  change (g.check B m && checkGates B m gs) = true
  simp only [h, tail, Bool.and_self]

private theorem replayRow (r : GateRow) (gs : List Gate) (B : ForestBoxes) (m : ℚ)
    (h : r.data = some (B,m)) (hs : checkGates B m gs = true) : r.check gs = true := by
  unfold GateRow.check
  rw [h]
  exact hs

open Lean Meta Elab Tactic in
private def checked (type proof : Expr) : TacticM Expr :=
  withOptions (Elab.async.set · false) do
    return mkConst (← mkAuxLemma [] type proof)

open Lean in
instance : ToExpr GridInterval where
  toTypeExpr := mkConst ``GridInterval
  toExpr v := mkApp2 (mkConst ``GridInterval.mk) (toExpr v.lo) (toExpr v.hi)

open Lean in
instance : ToExpr ComplexInterval where
  toTypeExpr := mkConst ``ComplexInterval
  toExpr v := mkApp2 (mkConst ``ComplexInterval.mk) (toExpr v.re) (toExpr v.im)

open Lean in
instance : ToExpr ForestBoxes where
  toTypeExpr := mkConst ``ForestBoxes
  toExpr v := mkApp4 (mkConst ``ForestBoxes.mk) (toExpr v.a) (toExpr v.b) (toExpr v.p) (toExpr v.q)

open Lean in
instance : ToExpr Rat where
  toTypeExpr := mkConst ``Rat
  toExpr v := mkApp2 (mkConst ``mkRat) (toExpr v.num) (toExpr v.den)

open Lean Meta Elab Tactic in
private unsafe def replayGates (B m gs : Expr) : TacticM Expr := do
  let current ← whnf gs
  if current.isAppOf ``List.nil then
    return mkApp2 (mkConst ``replayNil) B m
  unless current.isAppOf ``List.cons do
    throwError "expected a closed list of S27 gates"
  let args := current.getAppArgs
  let g := args[1]!
  let tail := args[2]!
  let choice := mkApp2 (mkConst ``Gate.cachedChoices) B g
  let literal := toExpr (← evalExpr (Array (Array ComplexInterval))
    (toTypeExpr (Array (Array ComplexInterval))) choice)
  let start ← IO.monoMsNow
  let hChoices ← checked (← mkEq choice literal) (← mkEqRefl literal)
  let check := mkApp3 (mkConst ``Gate.cachedCheck) g m literal
  let c ← IO.monoMsNow
  let valid ← checked (← mkEq check (mkConst ``true)) (← mkEqRefl (mkConst ``true))
  let e ← IO.monoMsNow
  logInfo m!"choice {c-start} ms, checker {e-c} ms"
  let rest ← replayGates B m tail
  return mkAppN (mkConst ``replayCons) #[B,m,g,tail,literal,hChoices,valid,rest]

open Lean in
private def gateRowArgs? (goal : Expr) : Option (Expr × Expr) := do
  let (_, lhs, rhs) ← goal.eq?
  if lhs.isAppOfArity ``GateRow.check 2 && rhs.isConstOf ``Bool.true then
    let args := lhs.getAppArgs
    args[0]?.bind fun row => args[1]?.map fun gs => (row, gs)
  else none

open Lean Meta Elab Tactic in
private unsafe def evalRowEnclosure (geometric : Expr) : TacticM (Option (ForestBoxes × Rat)) :=
  evalExpr (Option (ForestBoxes × Rat)) (toTypeExpr (Option (ForestBoxes × Rat))) geometric

open Lean in
@[noinline] private def quoteEnclosure (bounds : ForestBoxes × Rat) : Expr × Expr × Expr :=
  (toExpr (some bounds), toExpr bounds.1, toExpr bounds.2)

open Lean Meta Elab Tactic in
@[noinline] private unsafe def finishGateRow (row gates literal b mass : Expr) : TacticM Expr := do
  let geometric := mkApp (mkConst ``GateRow.data) row
  let ht ← mkEq geometric literal
  let hp ← mkEqRefl literal
  let start ← IO.monoMsNow
  let verified ← checked ht hp
  let e ← IO.monoMsNow
  logInfo m!"enclosure {e-start} ms"
  let h ← replayGates b mass gates
  return mkAppN (mkConst ``replayRow) #[row,gates,b,mass,verified,h]

open Lean Meta Elab Tactic in
private unsafe def gateRowProof (row gates : Expr) : TacticM Expr := do
  let value ← evalRowEnclosure (mkApp (mkConst ``GateRow.data) row)
  if let some bounds := value then
    let args := quoteEnclosure bounds
    finishGateRow row gates args.1 args.2.1 args.2.2
  else throwError "the S27 row check found an empty enclosure"

open Lean Meta Elab Tactic in
private unsafe def evalReplayGateRowUnsafe : TacticM Unit :=
  closeMainGoalUsing `s27_gate_certificate fun goal _ =>
    match gateRowArgs? goal with
    | none => throwError "expected an S27 gate row check"
    | some args => gateRowProof args.1 args.2

open Lean Elab Tactic in
@[implemented_by evalReplayGateRowUnsafe]
private opaque evalReplayGateRow : TacticM Unit

open Lean Elab Tactic in
elab "s27_gate_certificate" : tactic => evalReplayGateRow

end Bellman.SO2.S27
