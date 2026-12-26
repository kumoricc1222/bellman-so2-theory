import Bellman.RightPilot.Upper
import Bellman.RightPilot.Adaptive
import Bellman.RightPilot.GateBounds
import Lean.Util.CollectAxioms

open Lean Elab Command

#print axioms Bellman.RightPilot.upper_solution
#print axioms Bellman.RightPilot.exists_old_optimal
#print axioms Bellman.RightPilot.value_eq_optimum_toReal
#print axioms Bellman.RightPilot.optimal_curve
#print axioms Bellman.RightPilot.isosceles_endpoint
#print axioms Bellman.RightPilot.first_rectangle_mask_one
#print axioms Bellman.RightPilot.small_traversal
#print axioms Bellman.RightPilot.extra_mask
#print axioms Bellman.RightPilot.cut_bound
#print axioms Bellman.RightPilot.split_tight
#print axioms Bellman.SO2.master_so2_exact_121_500_to_half
#print axioms Bellman.SO2.S26.optimum_eq_above_event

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
