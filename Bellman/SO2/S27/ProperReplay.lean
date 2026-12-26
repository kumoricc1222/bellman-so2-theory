import Bellman.SO2.S27.ProperNumerics
import Bellman.SO2.S27.GateReplay

namespace Bellman.SO2.S27

open ComplexInterval

abbrev ForceInput := ComplexInterval × List ComplexInterval × ℤ

def checkForceInput : ForceInput → Bool :=
  fun (base, generators, budget) => ZonotopeCheck.check base generators budget

private def sideInputs (boxes : ProperForceBoxes) (bins : UniformArcBins)
    (initial allowHyp zeroOnly : Bool) : List ForceInput :=
  let atoms := boxes.atoms initial
  let (nx,y) := boxes.generators bins
  let hi := boxes.1.a.mul (GridInterval.point bins.width)
  let perBin := boxes.1.a.mul (GridInterval.point bins.binWidth)
  let budget := boxes.budget bins
  (List.range (2^atoms.length-1)).flatMap fun mask =>
    let atom := S28.atomSum (atoms.map Prod.fst) mask
    let der := S28.atomSum (atoms.map Prod.snd) mask
    let hiY := if initial then y.map (fun g => g.sub (der.smul perBin)) else y
    (cornerStates allowHyp).flatMap fun (x,hyp) =>
      let base := atom.add (boxes.offset x hyp)
      (base,nx++y,budget) :: if zeroOnly then [] else [(base.add (der.smul hi),nx++hiY,budget)]

private theorem checkSideMode_eq_inputs (boxes : ProperForceBoxes) (bins : UniformArcBins)
    (initial allowHyp zeroOnly : Bool) :
    boxes.checkSideMode bins initial allowHyp zeroOnly =
      (sideInputs boxes bins initial allowHyp zeroOnly).all checkForceInput := by
  cases zeroOnly <;> simp [ProperForceBoxes.checkSideMode, sideInputs, checkForceInput]

private theorem properFromReplay (r : TransferBox) (allowHyp : Bool) (boxes : ProperForceBoxes)
    (hb : properLegBox r = some boxes)
    (hbasis : (decide (0 < r.properBins.width) && midpointsGood r.properBins) = true)
    (initial terminal : List ForceInput)
    (hi : sideInputs boxes r.properBins true true false = initial)
    (ht : sideInputs boxes r.properBins false allowHyp false = terminal)
    (h₁ : initial.all checkForceInput = true) (h₂ : terminal.all checkForceInput = true) :
    properZonotopeCheck r allowHyp = true := by
  simp only [properZonotopeCheck, hb, ProperForceBoxes.checkSide, checkSideMode_eq_inputs,
    hbasis, hi, ht, h₁, h₂, Bool.and_self]

open Lean in
instance : ToExpr S28.ForceBoxes where
  toTypeExpr := mkConst ``S28.ForceBoxes
  toExpr v := mkApp4 (mkConst ``S28.ForceBoxes.mk) (toExpr v.a) (toExpr v.b) (toExpr v.c) (toExpr v.lambda)

open Lean Meta Elab Tactic in
private def checkedDefEq (lhs rhs : Expr) : TacticM Expr := do
  let type ← mkEq lhs rhs
  let proof ← mkEqRefl rhs
  withOptions (Elab.async.set · false) do
    return mkConst (← mkAuxLemma [] type proof)

open Lean in
@[noinline] private def quoteBoxes (b : ProperForceBoxes) : Expr × Expr := (toExpr (some b), toExpr b)

open Lean in
@[noinline] private def parseProper? (goal : Expr) : Option (Expr × Expr) := do
  let (_, lhs, rhs) ← goal.eq?
  if lhs.isAppOfArity ``properZonotopeCheck 2 && rhs.isConstOf ``Bool.true then
    let args := lhs.getAppArgs
    args[0]?.bind fun row => args[1]?.map fun hyp => (row, hyp)
  else none

open Lean Meta Elab Tactic in
private unsafe def evalProperBox (e : Expr) : TacticM (Option ProperForceBoxes) :=
  evalExpr (Option ProperForceBoxes) (toTypeExpr (Option ProperForceBoxes)) e

open Lean Meta Elab Tactic in
private unsafe def replayForceInputs (e : Expr) : TacticM (Expr × Expr × Expr) := do
  let v ← evalExpr (List ForceInput) (toTypeExpr (List ForceInput)) e
  let literal := toExpr v
  let definition ← checkedDefEq e literal
  let success := mkApp3 (mkConst ``List.all [0]) (toTypeExpr ForceInput) literal (mkConst ``checkForceInput)
  let proof ← checkedDefEq success (mkConst ``Bool.true)
  return (literal, definition, proof)

open Lean Meta Elab Tactic in
@[noinline] private unsafe def finishProper (r hyp literal boxes : Expr) : TacticM Expr := do
  let enclosure := mkApp (mkConst ``properLegBox) r
  let hEnclosure ← checkedDefEq enclosure literal
  let bins := mkApp (mkConst ``TransferBox.properBins) r
  let width := mkApp (mkConst ``UniformArcBins.width) bins
  let zero := toExpr (0 : Rat)
  let positive ← mkDecide (← mkLt zero width)
  let good := mkApp2 (mkConst ``Bool.and) positive (mkApp (mkConst ``midpointsGood) bins)
  let hGood ← checkedDefEq good (mkConst ``Bool.true)
  let t := mkConst ``Bool.true
  let f := mkConst ``Bool.false
  let initial ← replayForceInputs (mkAppN (mkConst ``sideInputs) #[boxes, bins, t, t, f])
  let terminal ← replayForceInputs (mkAppN (mkConst ``sideInputs) #[boxes, bins, f, hyp, f])
  return mkAppN (mkConst ``properFromReplay) #[r, hyp, boxes, hEnclosure, hGood,
    initial.1, terminal.1, initial.2.1, terminal.2.1, initial.2.2, terminal.2.2]

open Lean Meta Elab Tactic in
private unsafe def properProof (r hyp : Expr) : TacticM Expr := do
  let v ← evalProperBox (mkApp (mkConst ``properLegBox) r)
  if let some boxes := v then
    let args := quoteBoxes boxes
    finishProper r hyp args.1 args.2
  else throwError "the S27 proper check found an empty enclosure"

open Lean Elab Tactic in
private unsafe def evalProperReplayUnsafe : TacticM Unit :=
  closeMainGoalUsing `s27_proper_certificate fun goal _ =>
    match parseProper? goal with
    | none => throwError "expected an S27 proper zonotope check"
    | some args => properProof args.1 args.2

open Lean Elab Tactic in
@[implemented_by evalProperReplayUnsafe]
private opaque evalProperReplay : TacticM Unit

open Lean Elab Tactic in
elab "s27_proper_certificate" : tactic => evalProperReplay

end Bellman.SO2.S27
