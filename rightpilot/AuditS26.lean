import Bellman.RightPilot.Slab
import Bellman.RightPilot.RefinedMass
import Bellman.RightPilot.RefinedSolution
import Bellman.RightPilot.ColumnIdentity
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

#print axioms Bellman.RightPilot.root_window
#print axioms Bellman.RightPilot.mass_bound
#print axioms Bellman.RightPilot.prefix_columns
#print axioms Bellman.RightPilot.Band.reduce
#print axioms Bellman.RightPilot.cover_bands
#print axioms Bellman.RightPilot.solve_of_template
#print axioms Bellman.RightPilot.valid_small
#print axioms Bellman.RightPilot.project_cut
#print axioms Bellman.RightPilot.physical_bound
#print axioms Bellman.RightPilot.theta_cap
#print axioms Bellman.RightPilot.template_lower_of_edge
#print axioms Bellman.RightPilot.solve_of_edge_weights
#print axioms Bellman.RightPilot.tied_traversal
#print axioms Bellman.RightPilot.Selection.select_template
#print axioms Bellman.RightPilot.moving_contacts
#print axioms Bellman.RightPilot.moving_order
#print axioms Bellman.RightPilot.moving_edge
#print axioms Bellman.RightPilot.solve_of_weights
#print axioms Bellman.RightPilot.coarse_weights
#print axioms Bellman.RightPilot.tight_weights
#print axioms Bellman.RightPilot.Loose.bounds
#print axioms Bellman.RightPilot.middle_bounds
#print axioms Bellman.RightPilot.fifteen_bound
#print axioms Bellman.RightPilot.four_initial
#print axioms Bellman.RightPilot.SmallDerivative.critical_neg
#print axioms Bellman.RightPilot.small_valid
#print axioms Bellman.RightPilot.Large.large_exists
#print axioms Bellman.RightPilot.exact_below_event
#print axioms Bellman.RightPilot.exact26_from_six_25
#print axioms Bellman.RightPilot.solution_from_six_25

#print axioms Bellman.RightPilot.ExtensionDeriv.yRoot_strictAntiOn
#print axioms Bellman.RightPilot.Extension.bounds
#print axioms Bellman.RightPilot.Extension.root_bounds
#print axioms Bellman.RightPilot.Extension.lam2_nonpos_extended
#print axioms Bellman.RightPilot.Refined.checked
#print axioms Bellman.RightPilot.Refined.covered
#print axioms Bellman.RightPilot.Refined.contacts
#print axioms Bellman.RightPilot.Refined.mass_cap
#print axioms Bellman.RightPilot.Refined.solve_of_certificates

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
