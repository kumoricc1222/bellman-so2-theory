import Bellman.Common
import Bellman.Specialization.UniformCost
import Lean.Util.CollectAxioms

open Lean Elab Command
#print axioms Bellman.General.Forest.unified
#print axioms Bellman.General.Forest.escape_curve
#print axioms Bellman.General.Forest.existence
#print axioms Bellman.General.Forest.upper
#print axioms Bellman.General.Forest.dual
#print axioms Bellman.General.Forest.global_optimality
#print axioms Bellman.General.Forest.all_curves
#print axioms Bellman.Specialization.compatible
#print axioms Bellman.Specialization.limit
#print axioms Bellman.Specialization.asymptotic

#print axioms Bellman.General.coherent_marks
#print axioms Bellman.Geometry.interleave
#print axioms Bellman.Geometry.compact_face_force_split
#print axioms Bellman.Calibration.feasible_merge
#print axioms Bellman.Calibration.circular_force_complement
#print axioms Bellman.General.first_contact
#print axioms Bellman.General.tail_endpoints
#print axioms Bellman.Specialization.angleScore_lipschitz

#print axioms Bellman.General.Forest.joint_equality
#print axioms Bellman.General.source_law
#print axioms Bellman.General.Forest.normalized_mesh_prefix
#print axioms Bellman.General.placed_two_arc_bound
#print axioms Bellman.Analysis.inscribed_score_tendsto
#print axioms Bellman.Certification.finite_sinusoid_ties

#print axioms Bellman.General.Forest.similar_E
#print axioms Bellman.General.Forest.similar_m_image
#print axioms Bellman.General.Forest.mesh_grid_certificate
#print axioms Bellman.Certification.mixed_escape

#print axioms Bellman.General.Forest.source_chord
#print axioms Bellman.General.angular_split
#print axioms Bellman.General.angular_tail
#print axioms Bellman.General.contactPlan_equality
#print axioms Bellman.General.Forest.finite_grid_exists_finitelyCertified
#print axioms Bellman.Certification.weighted_existsUnique
#print axioms Bellman.Certification.weighted_eq_of_roots

#print axioms Bellman.General.profile_load
#print axioms Bellman.General.Forest.measurable_lifted_ray
#print axioms Bellman.Calibration.independent_pair_bound
#print axioms Bellman.Geometry.chain_time_of_sublist
#print axioms Bellman.Geometry.chain_time_left_of_sublist
#print axioms Bellman.Calibration.filtered_block_gapSlice
#print axioms Bellman.Calibration.discrete_sharp
#print axioms Bellman.Specialization.old_optimality
#print axioms Bellman.Specialization.score_transfer
#print axioms Bellman.General.Forest.separated_protected_grid
#print axioms Bellman.General.Forest.protected_atom_average
#print axioms Bellman.General.finite_atomic_tail
#print axioms Bellman.General.nonatomic_remainder

#print axioms Bellman.General.TraceBlock.masks
#print axioms Bellman.General.TraceBlock.force

#print axioms Bellman.General.Forest.profile_lower
#print axioms Bellman.General.Forest.profile_bound
#print axioms Bellman.General.Forest.source_chord_at
#print axioms Bellman.General.Forest.profile_work
#print axioms Bellman.General.Forest.Certified.finite_limit
#print axioms Bellman.General.Forest.grid_limit_lower
#print axioms Bellman.General.cyclic_whole_block_prefix
#print axioms Bellman.General.expanded_time_sorted
#print axioms Bellman.General.monotone_endpoint_choice
#print axioms Bellman.General.endpoint_choice_compatible
#print axioms Bellman.General.Forest.exists_protected_finite_witness
#print axioms Bellman.General.Forest.exists_protected_finitelyCertified
#print axioms Bellman.General.protected_windows
#print axioms Bellman.General.two_window_cut_error

#print axioms Bellman.General.adjacent_face
#print axioms Bellman.General.open_cone
#print axioms Bellman.General.coherent_closed_marks
#print axioms Bellman.General.same_vertex_slot
#print axioms Bellman.General.witness_arc
#print axioms Bellman.General.uniform_circle_cuts
#print axioms Bellman.Analysis.polygon_length
#print axioms Bellman.Calibration.true_step_work
#print axioms Bellman.Calibration.canonicalBits_force
#print axioms Bellman.Calibration.canonicalBits_eq
#print axioms Bellman.Calibration.envelope_chord
#print axioms Bellman.Calibration.merged_envelope
#print axioms Bellman.Calibration.same_ray_share
#print axioms Bellman.Specialization.simultaneous_coordinates
#print axioms Bellman.Specialization.old_operators
#print axioms Bellman.Specialization.conjugate_length

#print axioms Bellman.General.TraceBlock.fixed_mask
#print axioms Bellman.General.Forest.mesh_total
#print axioms Bellman.Analysis.arc_parameter
#print axioms Bellman.Analysis.arc_absolute_continuity
#print axioms Bellman.General.Forest.optimal_subsequence
#print axioms Bellman.Specialization.zero_cost
#print axioms Bellman.Specialization.angle_cost_bound
#print axioms Bellman.General.Forest.continuous_D
#print axioms Bellman.General.Forest.continuous_E
#print axioms Bellman.General.Forest.glue
#print axioms Bellman.General.arc_work
#print axioms Bellman.General.arc_speed
#print axioms Bellman.General.Forest.criterion
#print axioms Bellman.General.Forest.from_escaping_chains
#print axioms Bellman.Specialization.strip_limit
#print axioms Bellman.Specialization.value_infimum
#print axioms Bellman.General.Forest.calibration_bound
#print axioms Bellman.Calibration.surviving_nonempty_iff
#print axioms Bellman.Calibration.measurableSet_firstWin
#print axioms Bellman.SO2.cyclic_endRemoval_of_shortest
#print axioms Bellman.Geometry.interleaved_of_width

#print axioms Bellman.Analysis.compact_normalized
#print axioms Bellman.Analysis.continuous_initial
#print axioms Bellman.Analysis.initial_variation_add
#print axioms Bellman.Analysis.interpolant_hausdorff
#print axioms Bellman.Analysis.interpolant_length_le
#print axioms Bellman.Analysis.interpolant_near
#print axioms Bellman.Analysis.lsc_length
#print axioms Bellman.Calibration.angular_integral
#print axioms Bellman.Calibration.assigned_measure_bound
#print axioms Bellman.Calibration.atomic_integral
#print axioms Bellman.Calibration.canonicalBits_zero
#print axioms Bellman.Calibration.common_atom_fraction
#print axioms Bellman.Calibration.cutValue_erase
#print axioms Bellman.Calibration.exists_unique_firstWin
#print axioms Bellman.Calibration.finite_direction_bound
#print axioms Bellman.Calibration.gap_mask
#print axioms Bellman.Calibration.gap_mask_complement
#print axioms Bellman.Calibration.maskTest_complement
#print axioms Bellman.Calibration.mem_feasibleFrom_iff
#print axioms Bellman.Certification.arc_support
#print axioms Bellman.Certification.common_contraction
#print axioms Bellman.Certification.cover_roots
#print axioms Bellman.Certification.finite_phase_check
#print axioms Bellman.Certification.interpolate
#print axioms Bellman.Certification.weights
#print axioms Bellman.General.Forest.angular_escape
#print axioms Bellman.General.Forest.atomic_lower
#print axioms Bellman.General.Forest.balance
#print axioms Bellman.General.Forest.certified_bound
#print axioms Bellman.General.Forest.closed
#print axioms Bellman.General.Forest.contact_length
#print axioms Bellman.General.Forest.dist_le
#print axioms Bellman.General.Forest.finite_check
#print axioms Bellman.General.Forest.grid_mass
#print axioms Bellman.General.Forest.hull
#print axioms Bellman.General.Forest.inside
#print axioms Bellman.General.Forest.longest
#print axioms Bellman.General.Forest.matrix_poses
#print axioms Bellman.General.Forest.maximum
#print axioms Bellman.General.Forest.mesh_prefix
#print axioms Bellman.General.Forest.moving
#print axioms Bellman.General.Forest.normal_span
#print axioms Bellman.General.Forest.point
#print axioms Bellman.General.Forest.segment_score
#print axioms Bellman.General.Forest.sides
#print axioms Bellman.General.Forest.strict_dist
#print axioms Bellman.General.Forest.sum_normals
#print axioms Bellman.General.eliminate
#print axioms Bellman.General.hull_distance
#print axioms Bellman.General.inflate
#print axioms Bellman.General.orient
#print axioms Bellman.General.placed_sagitta_max
#print axioms Bellman.General.profile_split
#print axioms Bellman.General.solve
#print axioms Bellman.General.support_cont
#print axioms Bellman.General.weak_window_order
#print axioms Bellman.Geometry.distinctEndOrders_complete
#print axioms Bellman.Geometry.distinctEndOrders_length
#print axioms Bellman.Geometry.distinctEndOrders_nodup
#print axioms Bellman.Geometry.distinctEndOrders_sound
#print axioms Bellman.Geometry.shortest_boundary_route
#print axioms Bellman.Geometry.width_of_det
#print axioms Bellman.SO2.balanced_work_le
#print axioms Bellman.SO2.chainLength_reverse
#print axioms Bellman.SO2.edgeWork_eq
#print axioms Bellman.SO2.exists_cyclic_shortest_extreme_traversal
#print axioms Bellman.SO2.shortest_extreme_remainder_one_side
#print axioms Bellman.SO2.support_attained
#print axioms Bellman.Specialization.normals
#print axioms Bellman.Specialization.old_cost
#print axioms Bellman.Specialization.passive_coordinates
#print axioms Bellman.Specialization.rotate
#print axioms Bellman.Specialization.strip

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut state : Lean.CollectAxioms.State := {}
  for m in env.header.moduleNames do
    if m.toString.startsWith "Bellman." then
      if m.toString.startsWith "Bellman.SO2.S" && (m.toString.drop 13).toList.head?.any Char.isDigit then
        throwError "forbidden module {m}"
      IO.println s!"IMPORT|{m}"
  for (n, ci) in env.constants.toList do
    if !ci.isTheorem then continue
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[i.toNat]!
    unless mod.toString.startsWith "Bellman." do continue
    let (_, next) := ((Lean.CollectAxioms.collect n).run env).run state
    state := next
    let ax := state.axioms
    for a in ax do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "nonstandard dependency {a} in {n}"
    IO.println s!"PASS|{mod}|{n}|subset-of-{ax}"
    count := count + 1
  IO.println s!"TOTAL|{count}"
  if count == 0 then throwError "empty audit"
