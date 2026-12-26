import Bellman.RightPilot.RefinedFull
import Bellman.RightPilot.Arc25.Corner
import Bellman.RightPilot.Arc25.Phase
import Bellman.RightPilot.Arc25.MeshLimit
import Bellman.RightPilot.Arc25.OrderWitness
import Bellman.RightPilot.Arc25.RankedCircle
import Bellman.RightPilot.Arc25.PhysicalBlock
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
#print axioms Bellman.RightPilot.Refined.certified
#print axioms Bellman.RightPilot.Refined.solve_of_angles
#print axioms Bellman.RightPilot.Refined.coeff_boxes
#print axioms Bellman.RightPilot.Refined.bounds
#print axioms Bellman.RightPilot.RefinedSmallDerivative.critical_neg
#print axioms Bellman.RightPilot.Refined.small_valid
#print axioms Bellman.RightPilot.RefinedLarge.refined_large_exists
#print axioms Bellman.RightPilot.exact_refined
#print axioms Bellman.RightPilot.exact26_from_119_500
#print axioms Bellman.RightPilot.solution_from_119_500

#print axioms Bellman.RightPilot.Arc25.path_length
#print axioms Bellman.RightPilot.Arc25.visited
#print axioms Bellman.RightPilot.Arc25.escapes_of_cover
#print axioms Bellman.RightPilot.Arc25.arc_score
#print axioms Bellman.RightPilot.Arc25.all_angles
#print axioms Bellman.RightPilot.Arc25.endAngle_spec
#print axioms Bellman.RightPilot.Arc25.coordinates_contacts
#print axioms Bellman.RightPilot.Arc25.balance
#print axioms Bellman.RightPilot.Arc25.length_pairing
#print axioms Bellman.RightPilot.Arc25.len_eq_mass
#print axioms Bellman.RightPilot.Arc25.candidate_upper
#print axioms Bellman.RightPilot.Arc25.GeoBox.geometry_sound
#print axioms Bellman.RightPilot.Arc25.Geo.sound
#print axioms Bellman.RightPilot.Arc25.Cell.upper
#print axioms Bellman.RightPilot.Arc25.Atlas.checked
#print axioms Bellman.RightPilot.Arc25.Atlas.covers
#print axioms Bellman.RightPilot.Arc25.Atlas.upper
#print axioms Bellman.RightPilot.Arc25.scalar_iff
#print axioms Bellman.RightPilot.Arc25.SlopeBox.sin_sound
#print axioms Bellman.RightPilot.Arc25.SlopeBox.sqrt_checked
#print axioms Bellman.RightPilot.Arc25.newton_secant
#print axioms Bellman.RightPilot.Arc25.root_criterion
#print axioms Bellman.RightPilot.Arc25.residual_eval
#print axioms Bellman.RightPilot.Arc25.Formula.sound
#print axioms Bellman.RightPilot.Arc25.RowBounds.rows_root
#print axioms Bellman.RightPilot.Arc25.Cell.rootCheck_sound
#print axioms Bellman.RightPilot.Arc25.Cell.joinCheck_sound
#print axioms Bellman.RightPilot.Arc25.third_positive
#print axioms Bellman.RightPilot.Arc25.Atlas.branch_existsUnique
#print axioms Bellman.RightPilot.Arc25.Atlas.selected_mem
#print axioms Bellman.RightPilot.Arc25.Atlas.selected_upper
#print axioms Bellman.RightPilot.Arc25.Atlas.selected_continuous
#print axioms Bellman.RightPilot.Arc25.Atlas.arcLength_continuous
#print axioms Bellman.RightPilot.Arc25.Atlas.arc_left
#print axioms Bellman.RightPilot.Arc25.Atlas.arc_right
#print axioms Bellman.RightPilot.Arc25.Atlas.shorter_upper
#print axioms Bellman.RightPilot.Arc25.Atlas.value_le_min
#print axioms Bellman.RightPilot.Arc25.Atlas.solves_of_min_lower
#print axioms Bellman.RightPilot.Arc25.Atlas.value_lt_z_left
#print axioms Bellman.RightPilot.Arc25.Atlas.crossing_exists
#print axioms Bellman.RightPilot.Arc25.selected_profiles
#print axioms Bellman.RightPilot.Arc25.selected_window
#print axioms Bellman.RightPilot.Arc25.cutPrefix_bound_of_pairs
#print axioms Bellman.RightPilot.Arc25.window_chain_lower
#print axioms Bellman.RightPilot.Arc25.RootSlope.same_cell
#print axioms Bellman.RightPilot.Arc25.Atlas.arc_lower_secant
#print axioms Bellman.RightPilot.Arc25.totalLength_upper_secant
#print axioms Bellman.RightPilot.Arc25.Atlas.unique_crossing
#print axioms Bellman.RightPilot.Arc25.Atlas.crossing_spec
#print axioms Bellman.RightPilot.Arc25.Atlas.shorter_eq
#print axioms Bellman.RightPilot.Arc25.Atlas.strict_comparison
#print axioms Bellman.RightPilot.Arc25.min_lengths_not_differentiable
#print axioms Bellman.RightPilot.Arc25.value_not_differentiable_of_eq
#print axioms Bellman.RightPilot.Arc25.totalLength_shared_upper_secant
#print axioms Bellman.RightPilot.Arc25.Atlas.gap_growth
#print axioms Bellman.RightPilot.Arc25.Atlas.shared_crossing
#print axioms Bellman.RightPilot.Arc25.Atlas.shared_exclusions
#print axioms Bellman.RightPilot.Arc25.thirdForm_eval
#print axioms Bellman.RightPilot.Arc25.third_increase
#print axioms Bellman.RightPilot.Arc25.Atlas.leg3_strict
#print axioms Bellman.RightPilot.Arc25.Atlas.third_continuous
#print axioms Bellman.RightPilot.Arc25.Atlas.third_left_negative
#print axioms Bellman.RightPilot.Arc25.Atlas.third_right_positive
#print axioms Bellman.RightPilot.Arc25.Atlas.third_tail_pos
#print axioms Bellman.RightPilot.Arc25.Atlas.unique_onset
#print axioms Bellman.RightPilot.Arc25.Atlas.onset_spec
#print axioms Bellman.RightPilot.Arc25.Atlas.leg3_sign
#print axioms Bellman.RightPilot.Arc25.Atlas.arc_from_onset
#print axioms Bellman.RightPilot.Arc25.Atlas.arc_to_crossing
#print axioms Bellman.RightPilot.Arc25.Atlas.value_le_arc
#print axioms Bellman.RightPilot.Arc25.historicalMasks_count
#print axioms Bellman.RightPilot.Arc25.allowedPairs_counts
#print axioms Bellman.RightPilot.Arc25.allowedPair_iff
#print axioms Bellman.RightPilot.Arc25.Order.prefix_mask
#print axioms Bellman.RightPilot.Arc25.Order.historical_mask_witness
#print axioms Bellman.RightPilot.Arc25.Gap.shared_chord
#print axioms Bellman.RightPilot.Arc25.Gap.shared_cut
#print axioms Bellman.RightPilot.Arc25.selected_cumulative
#print axioms Bellman.RightPilot.Arc25.selected_atoms
#print axioms Bellman.RightPilot.Arc25.Gap.atoms_balance
#print axioms Bellman.RightPilot.Arc25.Gap.atoms_work
#print axioms Bellman.RightPilot.Arc25.windowForce_score
#print axioms Bellman.RightPilot.Arc25.selected_windowForce_prefix
#print axioms Bellman.RightPilot.Arc25.Gap.chain_lower
#print axioms Bellman.RightPilot.Arc25.cutPrefix_nested
#print axioms Bellman.RightPilot.Arc25.cutPrefix_nested_compl
#print axioms Bellman.RightPilot.Arc25.Gap.sum_before
#print axioms Bellman.RightPilot.Arc25.Gap.trace_eval
#print axioms Bellman.RightPilot.Arc25.Gap.before_enclosed
#print axioms Bellman.RightPilot.Arc25.Gap.block_lower
#print axioms Bellman.RightPilot.Arc25.cyclic_time_strip
#print axioms Bellman.RightPilot.Arc25.cyclic_rank_cut
#print axioms Bellman.RightPilot.Arc25.Gap.rank_before_iff
#print axioms Bellman.RightPilot.Arc25.Gap.blockAt_of_rank
#print axioms Bellman.RightPilot.Arc25.Gap.chronology_cut
#print axioms Bellman.RightPilot.Arc25.Gap.atomic_bounds_of_support
#print axioms Bellman.RightPilot.Arc25.Gap.score_of_support
#print axioms Bellman.RightPilot.Arc25.Gap.ranked_circle
#print axioms Bellman.RightPilot.Arc25.Gap.physical_block_lower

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
