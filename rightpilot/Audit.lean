import Bellman.RightPilot.Exact
import Bellman.RightPilot.GateBounds
import Bellman.RightPilot.GateGeometry
import Lean.Util.CollectAxioms

open Lean Elab Command
#print axioms Bellman.RightPilot.value_eq_optimum_toReal
#print axioms Bellman.RightPilot.optimal_curve
#print axioms Bellman.RightPilot.exact29
#print axioms Bellman.RightPilot.isosceles_endpoint
#print axioms Bellman.RightPilot.Gate.first_rectangle_label


set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut state : Lean.CollectAxioms.State := {}
  for (n, ci) in env.constants.toList do
    if !ci.isTheorem then continue
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[i.toNat]!
    unless mod.toString.startsWith "Bellman." || mod.toString == "Bellman" do continue
    let (_, next) := ((Lean.CollectAxioms.collect n).run env).run state
    state := next
    let ax := state.axioms
    for a in ax do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "nonstandard dependency {a} in {n}"
    if mod.toString.startsWith "Bellman.RightPilot." then
      IO.println s!"PASS|{mod}|{n}"
    count := count + 1
  IO.println s!"TOTAL|{count}|{state.axioms}"
  if count == 0 then throwError "empty audit"
