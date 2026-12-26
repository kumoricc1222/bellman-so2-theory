import Bellman.SO2.S27.Exact
import Bellman.SO2.S28.Interfaces
import Bellman.SO2.S28.ContactOrders
import Bellman.SO2.S28.Transfer
import Bellman.SO2.S28.ScalarCertificate
import Bellman.SO2.ArcForce
import Bellman.SO2.Crossing
import Bellman.SO2.ExtremeChords
import Bellman.SO2.ExtremeTraversal
import Bellman.SO2.FiniteBoundary
import Bellman.SO2.FiniteSources
import Bellman.SO2.SupportOrder
import Bellman.SO2.RootBox

import Bellman.SO2.ArcBins
import Bellman.SO2.S27.Branch
import Bellman.SO2.S27.RefinementAutomaton
import Bellman.SO2.S28.CleanMesh
import Bellman.SO2.S28.MeshLower
import Bellman.SO2.S28.Global
import Bellman.SO2.S27.Support
import Bellman.SO2.S27.FiniteCutCheck
import Bellman.SO2.S27.RightEndpoint
import Bellman.SO2.S27.AtomicChronology
import Bellman.SO2.S27.LowerReduction
import Bellman.SO2.S27.LowOrderCover
import Bellman.SO2.S27.OrderTrace
import Bellman.SO2.S27.LowFiniteLower
import Bellman.SO2.S27.VirtualArc
import Bellman.SO2.S27.MeshCalibration
import Bellman.SO2.S27.LowGlobalReduction
import Bellman.SO2.S27.Continuity
import Bellman.SO2.S27.MiddleMesh
import Bellman.SO2.S27.LeftEndpoint
import Bellman.SO2.S27.EndpointGlobal
import Bellman.SO2.S27.ContinuousBarriers
import Bellman.SO2.S27.OuterReduction
import Bellman.SO2.S27.OuterProjections
import Bellman.SO2.S27.OuterMesh
import Bellman.SO2.S27.OuterCuts
import Bellman.SO2.S27.ProperLowCover
import Bellman.SO2.S27.LowExact
import Bellman.SO2.S27.UpperInterval
import Bellman.SO2.S27.RefinementLower
import Bellman.SO2.S27.MiddleLower
import Bellman.SO2.S27.ZeroLateEntry
import Bellman.SO2.S27.LowExtension
import Bellman.SO2.S27.TerminalBlock

#print axioms Bellman.SO2.escapesAt_iff_matrix_triangle
#print axioms Bellman.SO2.escapesAt_iff_supportCost
#print axioms Bellman.SO2.length_lower_of_finite_support_bound
#print axioms Bellman.SO2.S29.endpoint_existsUnique
#print axioms Bellman.SO2.S29.upper_bound
#print axioms Bellman.SO2.S29.curve_lower_of_polygon_contacts
#print axioms Bellman.SO2.S29.exact_of_polygon_contacts
#print axioms Bellman.SO2.exists_interleaved_supports
#print axioms Bellman.SO2.S29.anchor_order_count
#print axioms Bellman.SO2.S29.exists_checkingWeights
#print axioms Bellman.SO2.S29.finite_support_bound
#print axioms Bellman.SO2.S29.exact
#print axioms Bellman.SO2.S29.zPath_is_optimal
#print axioms Bellman.SO2.S28.endpoint_angle_existsUnique
#print axioms Bellman.SO2.S28.endpoint_formula_eq_optimum
#print axioms Bellman.SO2.RootBox.existsUnique
#print axioms Bellman.SO2.RootBox.eq_root_of_image_subset
#print axioms Bellman.SO2.RootBox.of_ball_derivative
#print axioms Bellman.SO2.pair_opNNNorm_le_of_rows
#print axioms Bellman.SO2.S28.slot_event_existsUnique
#print axioms Bellman.SO2.S28.e27_mem_Ioo
#print axioms Bellman.SO2.S28.sector_root_exists_iff
#print axioms Bellman.SO2.S28.sector_root_existsUnique
#print axioms Bellman.SO2.S28.continuous_branchAngles
#print axioms Bellman.SO2.S28.length_candidate
#print axioms Bellman.SO2.S28.candidate_escapes
#print axioms Bellman.SO2.S28.upper_bound
#print axioms Bellman.SO2.S28.candidate_attains_at_right
#print axioms Bellman.SO2.S28.left_event_s27_equations
#print axioms Bellman.SO2.S28.left_event_length_matches_s27
#print axioms Bellman.SO2.initial_arc_force_le
#print axioms Bellman.SO2.terminal_arc_force_le
#print axioms Bellman.SO2.S28.transferred_middle_norm_le
#print axioms Bellman.SO2.shortest_order_no_crossing
#print axioms Bellman.SO2.shortest_extreme_remainder_one_side
#print axioms Bellman.SO2.exists_shortest_extreme_traversal
#print axioms Bellman.SO2.S28.anchor_order_classes
#print axioms Bellman.SO2.S28.inserted_time
#print axioms Bellman.SO2.finite_sources_work_le
#print axioms Bellman.SO2.RationalInterval.Expression.sound
#print axioms Bellman.SO2.support_extreme_triple_ccw
#print axioms Bellman.SO2.cyclic_endRemoval_of_shortest
#print axioms Bellman.SO2.exists_cyclic_shortest_extreme_traversal
#print axioms Bellman.SO2.EndRemoval.restrict
#print axioms Bellman.SO2.EndRemoval.expand_blocks
#print axioms Bellman.SO2.CyclicEndRemoval.restrict
#print axioms Bellman.SO2.CyclicEndRemoval.expand_blocks
#print axioms Bellman.SO2.S28.forest_mass_le_chain
#print axioms Bellman.SO2.S28.exists_forest_gap
#print axioms Bellman.SO2.S28.bc_candidate_lt_chain
#print axioms Bellman.SO2.S28.candidate_atlas_length_lt_one
#print axioms Bellman.SO2.S28.flat_chain_ge_one
#print axioms Bellman.SO2.S28.transfer_margins
#print axioms Bellman.SO2.S28.transferred_initial_norm_le

#print axioms Bellman.SO2.S27.ScalarRoot.branch_existsUnique
#print axioms Bellman.SO2.S27.branch_solves_contacts
#print axioms Bellman.SO2.S27.branch_angles_at_left
#print axioms Bellman.SO2.S27.branch_matches_s28
#print axioms Bellman.SO2.S27.OrderCover.checkFast_sound
#print axioms Bellman.SO2.S28.actual_base_barriers
#print axioms Bellman.SO2.S28.exists_checked_angle_box
#print axioms Bellman.SO2.S28.clean_mesh_initial
#print axioms Bellman.SO2.S28.clean_mesh_middle
#print axioms Bellman.SO2.S28.clean_mesh_terminal
#print axioms Bellman.SO2.ZonotopeCheck.sound
#print axioms Bellman.SO2.S28.exact_of_mesh_prefix

#print axioms Bellman.SO2.S28.candidate_globally_optimal
#print axioms Bellman.SO2.S27.length_candidate

#print axioms Bellman.SO2.S27.upper_bound
#print axioms Bellman.SO2.S27.candidate_optimal_at_right
#print axioms Bellman.SO2.S27.finite_mass_le_traversal
#print axioms Bellman.SO2.S28.exact_optimum
#print axioms Bellman.SO2.S27.GateRow.mass_le_chain_of_order
#print axioms Bellman.SO2.S27.FiniteGateFirstCell.exists_checked_row
#print axioms Bellman.SO2.S27.LowOrderCover.covered
#print axioms Bellman.SO2.S27.sharpRootCheck_sound
#print axioms Bellman.SO2.S27.OrderCover.run_of_endRemoval
#print axioms Bellman.SO2.S27.LowGateRows.exists_row
#print axioms Bellman.SO2.S27.LowOrderCover.shortest_lower_or_ordered
#print axioms Bellman.SO2.S27.initial_virtual_force_le
#print axioms Bellman.SO2.S27.terminal_virtual_force_le
#print axioms Bellman.SO2.S27.lower_of_mixed_mesh
#print axioms Bellman.SO2.S27.exact_at_right
#print axioms Bellman.SO2.S27.low_exact_of_continuous
#print axioms Bellman.SO2.S27.continuous_branchU
#print axioms Bellman.SO2.S27.continuous_radius_mass
#print axioms Bellman.SO2.S27.TransferRows.transfer_margins
#print axioms Bellman.SO2.S27.middle_mesh_norm_le
#print axioms Bellman.SO2.S27.candidate_length_at_left
#print axioms Bellman.SO2.S27.exact_at_left
#print axioms Bellman.SO2.S27.candidate_optimal_at_left
#print axioms Bellman.SO2.S27.LowOrderCover.ordered_times
#print axioms Bellman.SO2.S27.corner_barrier
#print axioms Bellman.SO2.S27.actual_weak_arc_barrier
#print axioms Bellman.SO2.S27.exists_chronological_arc_mesh
#print axioms Bellman.SO2.S27.middle_mixed_cut_le
#print axioms Bellman.SO2.S27.low_closed_exact_of_outer
#print axioms Bellman.SO2.S27.clean_outer_norm_le
#print axioms Bellman.SO2.S27.clean_outer_budgets
#print axioms Bellman.SO2.S27.clean_outer_mesh_norm_le
#print axioms Bellman.SO2.S27.initial_clean_mixed_cut_le
#print axioms Bellman.SO2.S27.terminal_clean_mixed_cut_le
#print axioms Bellman.SO2.S27.low_closed_exact_of_proper
#print axioms Bellman.SO2.S27.properLegBox_sound
#print axioms Bellman.SO2.S27.properLowRows_checked
#print axioms Bellman.SO2.S27.exists_properLowRow
#print axioms Bellman.SO2.S27.exact_low
#print axioms Bellman.SO2.S27.exact_upper
#print axioms Bellman.SO2.S27.refinement_lower_of_checked
#print axioms Bellman.SO2.S27.MiddleOrderCover.cover
#print axioms Bellman.SO2.S27.exact_of_middle_certificates
#print axioms Bellman.SO2.S27.transferMass_eq_zero_of_early_E
#print axioms Bellman.SO2.S27.exact_low_extended
#print axioms Bellman.SO2.S27.chronological_force_chord

#print axioms Bellman.SO2.S27.exact
