import Bellman.RightPilot.Mass
import Bellman.SO2.S26.ToEventGate

open Set Bellman.SO2 Bellman.SO2.S26
open Bellman.SO2.RationalInterval.Expression
open scoped ENNReal Bellman.SO2.S28
namespace Bellman.RightPilot

structure Band where
  Z : RationalInterval
  Y : RationalInterval

def Band.data (r : Band) : Option (S27.ForestBoxes × ℚ) := do
  if !(decide (6/25 ≤ r.Z.lo ∧ r.Z.hi ≤ 1/4) &&
    yRootBoxCheck (RationalInterval.point r.Z.lo) r.Y &&
    yRootBoxCheck (RationalInterval.point r.Z.hi) r.Y) then none else
    let X := GridInterval.round r.Z
    let U := GridInterval.round r.Y
    let a ← gridBounds X U S27.aExpr
    let b ← gridBounds X U S27.bExpr
    let m ← gridBounds X U massExpr
    some (⟨a, b, q0Box, q0Box⟩, m.rational.hi)

def Band.check (r : Band) (gs : List S27.Gate) : Bool :=
  below30AlphCheck gs &&
    match r.data with
    | none => false
    | some (B, m) => S27.checkGates B m gs
private theorem te_replayNil (B : S27.ForestBoxes) (m : ℚ) : S27.checkGates B m [] = true := rfl

private theorem te_replayCons (B : S27.ForestBoxes) (m : ℚ) (g : S27.Gate) (gs : List S27.Gate)
    (cs : Array (Array ComplexInterval)) (hcs : g.cachedChoices B = cs)
    (head : g.cachedCheck m cs = true) (tail : S27.checkGates B m gs = true) :
    S27.checkGates B m (g :: gs) = true := by
  have h : g.check B m = true := by rw [S27.Gate.check_eq_cached, hcs, head]
  change (g.check B m && S27.checkGates B m gs) = true
  simp only [h, tail, Bool.and_self]


/-- Cache repeated choices using checked equalities. The evaluator proposes
literal terms, each equality is submitted as a reflexivity proof to Lean. -/
private theorem replayBand (r : Band) (gs : List S27.Gate)
    (B : S27.ForestBoxes) (m : ℚ) (ha : below30AlphCheck gs = true)
    (hd : r.data = some (B, m)) (hc : S27.checkGates B m gs = true) :
    r.check gs = true := by simp [Band.check, ha, hd, hc]

open Lean Meta Elab Tactic in
private def teCheckedAux (type proof : Expr) : TacticM Expr :=
  withOptions (Elab.async.set · false) do
    return mkConst (← mkAuxLemma [] type proof)

open Lean Meta Elab Tactic in
private unsafe def evalBandData (e : Expr) : TacticM (Option (S27.ForestBoxes × Rat)) :=
  evalExpr (Option (S27.ForestBoxes × Rat)) (toTypeExpr (Option (S27.ForestBoxes × Rat))) e

open Lean Meta Elab Tactic in
private unsafe def replayBandGates (B m gs : Expr) : TacticM Expr := do
  let current ← whnf gs
  if current.isAppOf ``List.nil then
    return mkApp2 (mkConst ``te_replayNil) B m
  unless current.isAppOf ``List.cons do
    throwError "expected a closed list of S26 gates"
  let args := current.getAppArgs
  let g := args[1]!
  let tail := args[2]!
  let choice := mkApp2 (mkConst ``S27.Gate.cachedChoices) B g
  let literal := toExpr (← evalExpr (Array (Array ComplexInterval))
    (toTypeExpr (Array (Array ComplexInterval))) choice)
  let hChoices ← teCheckedAux (← mkEq choice literal) (← mkEqRefl literal)
  let check := mkApp3 (mkConst ``S27.Gate.cachedCheck) g m literal
  let valid ← teCheckedAux (← mkEq check (mkConst ``true)) (← mkEqRefl (mkConst ``true))
  let rest ← replayBandGates B m tail
  return mkAppN (mkConst ``te_replayCons) #[B, m, g, tail, literal, hChoices, valid, rest]

open Lean in
private def bandArgs? (goal : Expr) : Option (Expr × Expr) := do
  let (_, lhs, rhs) ← goal.eq?
  if lhs.isAppOfArity ``Band.check 2 && rhs.isConstOf ``Bool.true then
    let args := lhs.getAppArgs
    args[0]?.bind fun row => args[1]?.map fun gs => (row, gs)
  else none

open Lean in
@[noinline] private def quoteBandBounds (bounds : S27.ForestBoxes × Rat) : Expr × Expr × Expr :=
  (toExpr (some bounds), toExpr bounds.1, toExpr bounds.2)

open Lean Meta Elab Tactic in
@[noinline] private unsafe def finishBand (row gs literal bExpr mExpr : Expr) : TacticM Expr := do
  let dataExpr := mkApp (mkConst ``Band.data) row
  let verified ← teCheckedAux (← mkEq dataExpr literal) (← mkEqRefl literal)
  let alphExpr := mkApp (mkConst ``below30AlphCheck) gs
  let halph ← teCheckedAux (← mkEq alphExpr (mkConst ``true)) (← mkEqRefl (mkConst ``true))
  let hgates ← replayBandGates bExpr mExpr gs
  return mkAppN (mkConst ``replayBand) #[row, gs, bExpr, mExpr, halph, verified, hgates]

open Lean Meta Elab Tactic in
private unsafe def bandProof (row gs : Expr) : TacticM Expr := do
  let value ← evalBandData (mkApp (mkConst ``Band.data) row)
  let some bounds := value
    | throwError "the S26 non-template row check found an empty enclosure"
  let args := quoteBandBounds bounds
  finishBand row gs args.1 args.2.1 args.2.2

open Lean Meta Elab Tactic in
private unsafe def evalBandUnsafe : TacticM Unit :=
  closeMainGoalUsing `verify_band fun goal _ =>
    match bandArgs? goal with
    | none => throwError "expected an S26 non-template row check"
    | some args => bandProof args.1 args.2

open Lean Elab Tactic in
@[implemented_by evalBandUnsafe]
private opaque evalBand : TacticM Unit

open Lean Elab Tactic in
elab "verify_band" : tactic => evalBand


end Bellman.RightPilot
