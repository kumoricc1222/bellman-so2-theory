import Bellman.RightPilot.RefinedBox

open Bellman.SO2
namespace Bellman.RightPilot.Refined

private theorem ofCache (g : S27.Gate) (B : S27.ForestBoxes) (m : ℚ)
    (cs : Array (Array ComplexInterval)) (hcs : g.cachedChoices B = cs)
    (hc : g.cachedCheck m cs = true) : g.check B m = true := by
  rw [S27.Gate.check_eq_cached, hcs, hc]

/- Compute a proposal for the shared choices, then ask the kernel to check
both the table equality and every cut against that literal table. -/
open Lean Meta Elab Tactic in
private unsafe def replay (goal : Expr) : TacticM Expr := do
  let some (_,check,rhs) := goal.eq? | throwError "expected a Boolean equality"
  unless check.isAppOfArity ``S27.Gate.check 3 && rhs.isConstOf ``true do
    throwError "expected Gate.check = true"
  let args := check.getAppArgs
  let g := args[0]!
  let b := args[1]!
  let m := args[2]!
  let choice := mkApp2 (mkConst ``S27.Gate.cachedChoices) b g
  let literal := toExpr (← evalExpr (Array (Array ComplexInterval))
    (toTypeExpr (Array (Array ComplexInterval))) choice)
  withOptions (Elab.async.set · false) do
    let h ← mkAuxLemma [] (← mkEq choice literal) (← mkEqRefl literal)
    let test := mkApp3 (mkConst ``S27.Gate.cachedCheck) g m literal
    let hc ← mkAuxLemma [] (← mkEq test rhs) (← mkEqRefl rhs)
    return mkAppN (mkConst ``ofCache) #[g,b,m,literal,mkConst h,mkConst hc]

open Lean Meta Elab Tactic in
private unsafe def verifyUnsafe : TacticM Unit :=
  closeMainGoalUsing `verify_refined_gate fun goal _ => replay goal

open Lean Elab Tactic in
@[implemented_by verifyUnsafe]
private opaque verify : TacticM Unit

open Lean Elab Tactic in
elab "verify_refined_gate" : tactic => verify

end Bellman.RightPilot.Refined
