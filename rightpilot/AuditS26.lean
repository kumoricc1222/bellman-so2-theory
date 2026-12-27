import Bellman.RightPilot.Arc23.Angles
import Bellman.RightPilot.Arc23.Sector
import Bellman.RightPilot.Arc23.Determinant
import Bellman.RightPilot.Arc24.ExactLow
import Bellman.RightPilot.Arc24.PrefixEvent
import Bellman.RightPilot.Arc24.NormalDisk
import Bellman.RightPilot.Arc24.OtherDisk
import Bellman.RightPilot.Arc24.SplitPairing
import Bellman.RightPilot.Arc24.Bracket
import Bellman.RightPilot.Arc24.Controls
import Bellman.RightPilot.Continue25.ExactContact
import Bellman.RightPilot.Arc25.ExactShared
import Bellman.RightPilot.Arc25.WideProjection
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

-- Keep individual kernel dependency reports for the main conclusions.
-- Use the same Lean collector with a shared visited set for the whole
-- named list. The all-module check below starts again from empty state.
#print axioms Bellman.RightPilot.solution_from_contact
#print axioms Bellman.RightPilot.Arc23.Events.Frame.nonsingular
#print axioms Bellman.RightPilot.Arc23.solves_at_event
#print axioms Bellman.RightPilot.Arc23.event_eq
#print axioms Bellman.RightPilot.Arc23.prefix_bracket
#print axioms Bellman.RightPilot.Arc23.mu_vanishes
#print axioms Bellman.RightPilot.Arc23.Events.disk_iff
#print axioms Bellman.RightPilot.Arc23.Events.Frame.signs
#print axioms Bellman.RightPilot.Arc23.Events.Frame.entry
#print axioms Bellman.RightPilot.Arc23.Contacts.existsUnique_contact
#print axioms Bellman.RightPilot.solution_from_prefix
#print axioms Bellman.RightPilot.Arc24.Joined.optimal_from_event
#print axioms Bellman.RightPilot.Arc24.Tail.direct_from_event
#print axioms Bellman.RightPilot.Arc24.LowFixed.fixed_all
#print axioms Bellman.RightPilot.Arc24.LowSweep.sweep_valid
#print axioms Bellman.RightPilot.solution_from_21_100
#print axioms Bellman.RightPilot.Arc24.Joined.optimal
#print axioms Bellman.RightPilot.Arc24.Tail.direct
#print axioms Bellman.RightPilot.Arc24.Tail.geometric_visits
#print axioms Bellman.RightPilot.Arc24.Tail.before_enclosed
#print axioms Bellman.RightPilot.Arc24.Tail.chord
#print axioms Bellman.RightPilot.Arc24.MassCap.left_price
#print axioms Bellman.RightPilot.Arc24.Joined.solves_of_direct
#print axioms Bellman.RightPilot.Arc24.MassCap.price
#print axioms Bellman.RightPilot.Arc24.Joined.upper
#print axioms Bellman.RightPilot.Arc24.Joined.solves_at_threshold
#print axioms Bellman.RightPilot.Arc24.Joined.candidate_escapes
#print axioms Bellman.RightPilot.Arc24.Joined.candidate_length
#print axioms Bellman.RightPilot.Arc24.Prefix.event_spec
#print axioms Bellman.RightPilot.Arc24.Prefix.disk_iff
#print axioms Bellman.RightPilot.Arc24.OtherDisk.joined_x
#print axioms Bellman.RightPilot.Arc24.NormalDisk.joined_bound
#print axioms Bellman.RightPilot.Arc24.SplitPairing.pairing
#print axioms Bellman.RightPilot.Arc24.Band.threshold_bounds
#print axioms Bellman.RightPilot.Arc24.Band.original_sign
#print axioms Bellman.RightPilot.Arc24.Band.pair_iff
#print axioms Bellman.RightPilot.Arc24.Band.at_threshold
#print axioms Bellman.RightPilot.Arc24.Band.length_sign
#print axioms Bellman.RightPilot.Arc24.Band.unique_event
#print axioms Bellman.RightPilot.Continue25.Contact.unique_contact
#print axioms Bellman.RightPilot.Continue25.Contact.force_at_threshold
#print axioms Bellman.RightPilot.solution_from_1707_8000
#print axioms Bellman.RightPilot.solution_from_221_1000
#print axioms Bellman.RightPilot.Continue25.exact_arc
#print axioms Bellman.RightPilot.solution_from_237_1000
#print axioms Bellman.RightPilot.Arc25.exact_shared
#print axioms Bellman.RightPilot.Arc25.both_at_crossing
#print axioms Bellman.RightPilot.Arc25.value_not_differentiable
#print axioms Bellman.RightPilot.Arc25.Gap.wide_chord

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names : Array Name := #[
    ``Bellman.RightPilot.Arc23.Reflection.refl_adjoint,
    ``Bellman.RightPilot.Arc23.Reflection.refl_twice,
    ``Bellman.RightPilot.Arc23.Reflection.norm_refl,
    ``Bellman.RightPilot.Arc23.Reflection.reflection_identity,
    ``Bellman.RightPilot.Arc23.Reflection.ur_quadrant,
    ``Bellman.RightPilot.Arc23.Reflection.force_jumps,
    ``Bellman.RightPilot.Arc23.Reflection.force_units,
    ``Bellman.RightPilot.Arc23.Reflection.n0_factor,
    ``Bellman.RightPilot.Arc23.Reflection.lambda_balance,
    ``Bellman.RightPilot.Arc23.Reflection.n0_eq,
    ``Bellman.RightPilot.Arc23.Reflection.d_lam,
    ``Bellman.RightPilot.Arc23.Reflection.d_nu,
    ``Bellman.RightPilot.Arc23.Reflection.d_dot_w_nt,
    ``Bellman.RightPilot.Arc23.Reflection.reverse,
    ``Bellman.RightPilot.Arc23.Events.lower_decreases,
    ``Bellman.RightPilot.Arc23.Events.upper_decreases,
    ``Bellman.RightPilot.Arc23.Events.left_spec,
    ``Bellman.RightPilot.Arc23.Events.right_spec,
    ``Bellman.RightPilot.Arc23.Events.left_lt_right,
    ``Bellman.RightPilot.Arc23.Events.active_iff,
    ``Bellman.RightPilot.Arc23.Events.bounds,
    ``Bellman.RightPilot.Arc23.Events.upper_gap,
    ``Bellman.RightPilot.Arc23.Events.lower_gap,
    ``Bellman.RightPilot.Arc23.Events.radicand_pos,
    ``Bellman.RightPilot.Arc23.Events.signal_upper,
    ``Bellman.RightPilot.Arc23.Events.signal_lower,
    ``Bellman.RightPilot.Arc23.Events.disk_iff,
    ``Bellman.RightPilot.Arc23.Events.Frame.d_eta,
    ``Bellman.RightPilot.Arc23.Events.Frame.d_cs,
    ``Bellman.RightPilot.Arc23.Events.Frame.d_ss,
    ``Bellman.RightPilot.Arc23.Events.Frame.mu_scaled,
    ``Bellman.RightPilot.Arc23.Events.Frame.dn_scaled,
    ``Bellman.RightPilot.Arc23.Events.Frame.mu_sign,
    ``Bellman.RightPilot.Arc23.Events.Frame.dn_sign,
    ``Bellman.RightPilot.Arc23.Events.Frame.root_of_angle,
    ``Bellman.RightPilot.Arc23.Events.Frame.mu_zero,
    ``Bellman.RightPilot.Arc23.Events.Frame.dn_zero,
    ``Bellman.RightPilot.Arc23.Events.Frame.signs,
    ``Bellman.RightPilot.Arc23.Events.Frame.factor,
    ``Bellman.RightPilot.Arc23.Events.Frame.disk,
    ``Bellman.RightPilot.Arc23.Events.Frame.unit_iff,
    ``Bellman.RightPilot.Arc23.Events.Frame.exterior,
    ``Bellman.RightPilot.Arc23.Events.Frame.quadrant,
    ``Bellman.RightPilot.Arc23.Events.Frame.nu_pos,
    ``Bellman.RightPilot.Arc23.Events.Frame.lambda_pos,
    ``Bellman.RightPilot.Arc23.Events.Frame.vertical,
    ``Bellman.RightPilot.Arc23.Events.Frame.kappa_pos,
    ``Bellman.RightPilot.Arc23.Events.Frame.entry,
    ``Bellman.RightPilot.Arc23.Events.Frame.determinant,
    ``Bellman.RightPilot.Arc23.Events.Frame.nonsingular,
    ``Bellman.RightPilot.Arc23.EndGeometry.contact,
    ``Bellman.RightPilot.Arc23.EndGeometry.cy,
    ``Bellman.RightPilot.Arc23.EndGeometry.cx,
    ``Bellman.RightPilot.Arc23.EndGeometry.tangent_eq,
    ``Bellman.RightPilot.Arc23.EndGeometry.tail_length,
    ``Bellman.RightPilot.Arc23.EndGeometry.unique_position,
    ``Bellman.RightPilot.Arc23.Contacts.contact_iff,
    ``Bellman.RightPilot.Arc23.Contacts.contactSolution_spec,
    ``Bellman.RightPilot.Arc23.Contacts.contactSolution_unique,
    ``Bellman.RightPilot.Arc23.Contacts.existsUnique_contact,
    ``Bellman.RightPilot.Arc23.Contacts.start_tangent_unit,
    ``Bellman.RightPilot.Arc23.Contacts.start_segment,
    ``Bellman.RightPilot.Arc23.Contacts.start_length,
    ``Bellman.RightPilot.Arc23.PrefixAngle.cos_eq,
    ``Bellman.RightPilot.Arc23.PrefixAngle.sin_eq,
    ``Bellman.RightPilot.Arc23.mass_at_event,
    ``Bellman.RightPilot.Arc23.start_at_event,
    ``Bellman.RightPilot.Arc23.finish_at_event,
    ``Bellman.RightPilot.Arc23.expression_eq,
    ``Bellman.RightPilot.Arc23.solves_at_event,
    ``Bellman.RightPilot.Arc23.identified,
    ``Bellman.RightPilot.Arc23.event_eq,
    ``Bellman.RightPilot.Arc23.prefix_bracket,
    ``Bellman.RightPilot.Arc23.mu_vanishes,
    ``Bellman.RightPilot.Arc23.active_range,
    ``Bellman.RightPilot.solution_from_prefix,
    ``Bellman.RightPilot.Arc24.Joined.optimal_from_event,
    ``Bellman.RightPilot.Arc24.Joined.optimal_low_of_certificates,
    ``Bellman.RightPilot.Arc24.Joined.flat_low,
    ``Bellman.RightPilot.Arc24.Tail.direct_from_event,
    ``Bellman.RightPilot.Arc25.Gap.refined_mark_support_of_mem,
    ``Bellman.RightPilot.Arc24.LowFixed.fixed_all,
    ``Bellman.RightPilot.Arc24.LowSweep.sweep_valid,
    ``Bellman.RightPilot.Arc24.LowFixed.group0,
    ``Bellman.RightPilot.Arc24.LowFixed.group1,
    ``Bellman.RightPilot.Arc24.LowFixed.group2,
    ``Bellman.RightPilot.Arc24.LowFixed.group3,
    ``Bellman.RightPilot.Arc24.LowFixed.group4,
    ``Bellman.RightPilot.Arc24.LowFixed.group5,
    ``Bellman.RightPilot.Arc24.LowFixed.group6,
    ``Bellman.RightPilot.Arc24.LowFixed.group7,
    ``Bellman.RightPilot.Arc24.LowSweep.good0,
    ``Bellman.RightPilot.Arc24.LowSweep.good1,
    ``Bellman.RightPilot.Arc24.LowSweep.good2,
    ``Bellman.RightPilot.Arc24.LowSweep.good3,
    ``Bellman.RightPilot.Arc24.LowSweep.good4,
    ``Bellman.RightPilot.solution_from_21_100,
    ``Bellman.RightPilot.Arc24.Joined.optimal,
    ``Bellman.RightPilot.Arc24.MassCap.left_price_of_bound,
    ``Bellman.RightPilot.Arc24.MassCap.left_price,
    ``Bellman.RightPilot.Arc24.Tail.signs,
    ``Bellman.RightPilot.Arc24.Tail.bounds,
    ``Bellman.RightPilot.Arc24.Tail.Bounds.unit,
    ``Bellman.RightPilot.Arc24.Tail.Bounds.diameter,
    ``Bellman.RightPilot.Arc24.Tail.first_to_post,
    ``Bellman.RightPilot.Arc24.Tail.wide_chord,
    ``Bellman.RightPilot.Arc24.Tail.chord,
    ``Bellman.RightPilot.Arc24.Tail.radius21,
    ``Bellman.RightPilot.Arc24.Tail.window,
    ``Bellman.RightPilot.Arc24.Tail.split_weight,
    ``Bellman.RightPilot.Arc24.Tail.atoms_balance,
    ``Bellman.RightPilot.Arc24.Tail.atoms_work,
    ``Bellman.RightPilot.Arc24.Tail.trace_atoms,
    ``Bellman.RightPilot.Arc24.Tail.chain_of_cuts,
    ``Bellman.RightPilot.Arc24.Tail.sum_before,
    ``Bellman.RightPilot.Arc24.Tail.before_enclosed,
    ``Bellman.RightPilot.Arc24.Tail.cut_of_rank,
    ``Bellman.RightPilot.Arc24.Tail.physical_of_cuts,
    ``Bellman.RightPilot.Arc24.Tail.supportsVisits_of_marked_max,
    ``Bellman.RightPilot.Arc24.Tail.movingAngle_between,
    ``Bellman.RightPilot.Arc24.Tail.phase_between,
    ``Bellman.RightPilot.Arc24.Tail.movingAngle_phase_sorted,
    ``Bellman.RightPilot.Arc24.Tail.angleAt_mono,
    ``Bellman.RightPilot.Arc24.Tail.geometric_visits,
    ``Bellman.RightPilot.Arc24.Tail.direct,
    ``Bellman.RightPilot.Arc24.MassCap.term_eval,
    ``Bellman.RightPilot.Arc24.MassCap.term_upper,
    ``Bellman.RightPilot.Arc24.MassCap.left_checked,
    ``Bellman.RightPilot.Arc24.MassCap.right_checked,
    ``Bellman.RightPilot.Arc24.MassCap.joint_check,
    ``Bellman.RightPilot.Arc24.MassCap.joint_bound,
    ``Bellman.RightPilot.Arc24.MassCap.price,
    ``Bellman.RightPilot.Arc24.Joined.prices,
    ``Bellman.RightPilot.Arc24.Joined.moving,
    ``Bellman.RightPilot.Arc24.Joined.solves_of_direct,
    ``Bellman.RightPilot.Arc24.Left.checked,
    ``Bellman.RightPilot.Arc24.Left.unique,
    ``Bellman.RightPilot.Arc24.Left.at_junction,
    ``Bellman.RightPilot.Arc24.Left.length_pos,
    ``Bellman.RightPilot.Arc24.Left.original_unique,
    ``Bellman.RightPilot.Arc24.Left.cover,
    ``Bellman.RightPilot.Arc24.Left.other_positive,
    ``Bellman.RightPilot.Arc24.Joined.continuous,
    ``Bellman.RightPilot.Arc24.Joined.forces,
    ``Bellman.RightPilot.Arc24.Joined.original_unique,
    ``Bellman.RightPilot.Arc24.Joined.original_sign,
    ``Bellman.RightPilot.Arc24.Joined.arc_order,
    ``Bellman.RightPilot.Arc24.Frame.jumps,
    ``Bellman.RightPilot.Arc24.Band.front_positive,
    ``Bellman.RightPilot.Arc24.Segments.cover,
    ``Bellman.RightPilot.Arc24.Segments.tail_positive,
    ``Bellman.RightPilot.Arc24.actual_tangents,
    ``Bellman.RightPilot.Arc24.Joined.other_positive,
    ``Bellman.RightPilot.Arc24.Joined.straight_lengths,
    ``Bellman.RightPilot.Arc24.path_length,
    ``Bellman.RightPilot.Arc24.path_variation,
    ``Bellman.RightPilot.Arc24.pairing,
    ``Bellman.RightPilot.Arc24.signed_sum,
    ``Bellman.RightPilot.Arc24.Joined.lengths_spec,
    ``Bellman.RightPilot.Arc24.Joined.normalized_length,
    ``Bellman.RightPilot.Arc24.Joined.candidate_length,
    ``Bellman.RightPilot.Arc24.Joined.candidate_real_length,
    ``Bellman.RightPilot.Arc24.Joined.candidate_rectifiable,
    ``Bellman.RightPilot.Arc24.Joined.at_threshold_points,
    ``Bellman.RightPilot.Arc24.Joined.length_at_threshold,
    ``Bellman.RightPilot.Arc24.contacts24_of_contacts,
    ``Bellman.RightPilot.Arc24.escapes_of_cover,
    ``Bellman.RightPilot.Arc24.all_angles,
    ``Bellman.RightPilot.Arc24.escapes,
    ``Bellman.RightPilot.Arc24.Joined.contacts_geometry,
    ``Bellman.RightPilot.Arc24.Joined.escape_of_margins,
    ``Bellman.RightPilot.Arc24.Coordinates.values,
    ``Bellman.RightPilot.Arc24.Score.term_eval,
    ``Bellman.RightPilot.Arc24.Centered.bound_sound,
    ``Bellman.RightPilot.Arc24.Angular.cover,
    ``Bellman.RightPilot.Arc24.Angular.good_sound,
    ``Bellman.RightPilot.Arc24.Angular.sound,
    ``Bellman.RightPilot.Arc24.Angular.checked,
    ``Bellman.RightPilot.Arc24.Angular.margins,
    ``Bellman.RightPilot.Arc24.Joined.candidate_escapes,
    ``Bellman.RightPilot.Arc24.Joined.upper,
    ``Bellman.RightPilot.Arc24.Joined.solves_at_threshold,
    ``Bellman.RightPilot.Arc24.NormalDisk.joined_bound,
    ``Bellman.RightPilot.Arc24.OtherDisk.joined_x,
    ``Bellman.RightPilot.Arc24.OtherDisk.unit_u,
    ``Bellman.RightPilot.Arc24.Prefix.term_eval,
    ``Bellman.RightPilot.Arc24.Prefix.gap_le_iff,
    ``Bellman.RightPilot.Arc24.Prefix.force_eq,
    ``Bellman.RightPilot.Arc24.Prefix.strict_decrease,
    ``Bellman.RightPilot.Arc24.PrefixPoints.left_sign,
    ``Bellman.RightPilot.Arc24.PrefixPoints.right_sign,
    ``Bellman.RightPilot.Arc24.Prefix.G_continuous,
    ``Bellman.RightPilot.Arc24.Prefix.event_exists,
    ``Bellman.RightPilot.Arc24.Prefix.event_spec,
    ``Bellman.RightPilot.Arc24.Prefix.event_lt_contact,
    ``Bellman.RightPilot.Arc24.Prefix.disk_iff,
    ``Bellman.RightPilot.Arc24.Prefix.unit_iff,
    ``Bellman.RightPilot.Arc24.SplitPairing.pairing,
    ``Bellman.RightPilot.Arc24.SplitPairing.length_difference,
    ``Bellman.RightPilot.Arc24.SplitPairing.equal_length_of_zero,
    ``Bellman.RightPilot.Arc24.SplitPairing.equal_length_of_unit,
    ``Bellman.RightPilot.Arc24.Band.localized,
    ``Bellman.RightPilot.Arc24.Band.left_sign,
    ``Bellman.RightPilot.Arc24.Band.right_sign,
    ``Bellman.RightPilot.Arc24.Band.threshold_bounds,
    ``Bellman.RightPilot.Arc24.Band.unit_directions,
    ``Bellman.RightPilot.Arc24.contacts_iff,
    ``Bellman.RightPilot.Arc24.Band.original_unique,
    ``Bellman.RightPilot.Arc24.Band.original_sign,
    ``Bellman.RightPilot.Arc24.Equations.system_zero_iff,
    ``Bellman.RightPilot.Arc24.Equations.residual_eval,
    ``Bellman.RightPilot.Arc24.Box.unique,
    ``Bellman.RightPilot.Arc24.Box.continuous_branch,
    ``Bellman.RightPilot.Arc24.Band.checked,
    ``Bellman.RightPilot.Arc24.Band.reject_singular,
    ``Bellman.RightPilot.Arc24.Band.reject_missing_axis,
    ``Bellman.RightPilot.Arc24.Band.reject_reversed,
    ``Bellman.RightPilot.Arc24.Band.unique,
    ``Bellman.RightPilot.Arc24.Band.pair_iff,
    ``Bellman.RightPilot.Arc24.Band.continuous,
    ``Bellman.RightPilot.Arc24.contact_root,
    ``Bellman.RightPilot.Arc24.selected_contact_bounds,
    ``Bellman.RightPilot.Arc24.Band.at_threshold,
    ``Bellman.RightPilot.Arc24.Band.decreasing_sound,
    ``Bellman.RightPilot.Arc24.Band.num_decreases,
    ``Bellman.RightPilot.Arc24.Band.den_pos,
    ``Bellman.RightPilot.Arc24.Band.det_pos,
    ``Bellman.RightPilot.Arc24.Linear.length_equation,
    ``Bellman.RightPilot.Arc24.Linear.existsUnique_solves,
    ``Bellman.RightPilot.Arc24.Frame.atomic_iff,
    ``Bellman.RightPilot.Arc24.Frame.center_eq,
    ``Bellman.RightPilot.Arc24.Frame.num_eq,
    ``Bellman.RightPilot.Arc24.Frame.den_eq,
    ``Bellman.RightPilot.Arc24.collapsed_configuration,
    ``Bellman.RightPilot.Arc24.Band.unique_lengths,
    ``Bellman.RightPilot.Arc24.Band.length_of_fits,
    ``Bellman.RightPilot.Arc24.Band.length_zero,
    ``Bellman.RightPilot.Arc24.Band.length_sign,
    ``Bellman.RightPilot.Arc24.Band.unique_event,
    ``Bellman.RightPilot.Continue25.terminal_disk,
    ``Bellman.RightPilot.Continue25.terminal_sound,
    ``Bellman.RightPilot.Continue25.checked_terminal,
    ``Bellman.RightPilot.Continue25.sign_profiles,
    ``Bellman.RightPilot.Continue25.edge91,
    ``Bellman.RightPilot.Continue25.profiles_edge,
    ``Bellman.RightPilot.Continue25.arc_to_crossing,
    ``Bellman.RightPilot.solution_from_1707_8000,
    ``Bellman.RightPilot.Continue25.contact_mem,
    ``Bellman.RightPilot.Continue25.contact_price,
    ``Bellman.RightPilot.Continue25.Contact.balance_decreases,
    ``Bellman.RightPilot.Continue25.Contact.continuous_balance,
    ``Bellman.RightPilot.Continue25.Contact.positive_left,
    ``Bellman.RightPilot.Continue25.Contact.negative_right,
    ``Bellman.RightPilot.Continue25.Contact.unique_contact,
    ``Bellman.RightPilot.Continue25.Contact.threshold_spec,
    ``Bellman.RightPilot.Continue25.Contact.sign_iff,
    ``Bellman.RightPilot.Continue25.Contact.norm_balance,
    ``Bellman.RightPilot.Continue25.Contact.disk_iff,
    ``Bellman.RightPilot.Continue25.Contact.force_at_threshold,
    ``Bellman.RightPilot.Continue25.Contact.first_gates,
    ``Bellman.RightPilot.Continue25.Contact.endpoint,
    ``Bellman.RightPilot.Continue25.Contact.realizes,
    ``Bellman.RightPilot.Continue25.Contact.optimal_arc,
    ``Bellman.RightPilot.solution_from_contact,
    ``Bellman.RightPilot.physical_bound_for,
    ``Bellman.RightPilot.Refined.lower_of_groups_at,
    ``Bellman.RightPilot.Arc25.Gap.window21,
    ``Bellman.RightPilot.Arc25.Gap.physical_of_cuts,
    ``Bellman.RightPilot.Continue25.Fixed.fixed_all,
    ``Bellman.RightPilot.Continue25.profiles221,
    ``Bellman.RightPilot.Continue25.direct,
    ``Bellman.RightPilot.Continue25.lower,
    ``Bellman.RightPilot.Continue25.solves,
    ``Bellman.RightPilot.Continue25.arc_of_gates,
    ``Bellman.RightPilot.Continue25.mass_strictAntiOn,
    ``Bellman.RightPilot.Continue25.Partition.sound,
    ``Bellman.RightPilot.Continue25.partition_ok,
    ``Bellman.RightPilot.Continue25.cover,
    ``Bellman.RightPilot.Continue25.all_good,
    ``Bellman.RightPilot.Continue25.sweep_valid_sum,
    ``Bellman.RightPilot.Continue25.samples_ok,
    ``Bellman.RightPilot.Continue25.fixed_covered,
    ``Bellman.RightPilot.Continue25.sweep_covered,
    ``Bellman.RightPilot.Continue25.price_bounds,
    ``Bellman.RightPilot.Continue25.finite_gates,
    ``Bellman.RightPilot.Continue25.exact_arc,
    ``Bellman.RightPilot.solution_from_221_1000,
    ``Bellman.RightPilot.upper_solution,
    ``Bellman.RightPilot.exists_old_optimal,
    ``Bellman.RightPilot.value_eq_optimum_toReal,
    ``Bellman.RightPilot.optimal_curve,
    ``Bellman.RightPilot.isosceles_endpoint,
    ``Bellman.RightPilot.first_rectangle_mask_one,
    ``Bellman.RightPilot.small_traversal,
    ``Bellman.RightPilot.extra_mask,
    ``Bellman.RightPilot.cut_bound,
    ``Bellman.RightPilot.split_tight,
    ``Bellman.SO2.master_so2_exact_121_500_to_half,
    ``Bellman.SO2.S26.optimum_eq_above_event,
    ``Bellman.RightPilot.root_window,
    ``Bellman.RightPilot.mass_bound,
    ``Bellman.RightPilot.prefix_columns,
    ``Bellman.RightPilot.Band.reduce,
    ``Bellman.RightPilot.cover_bands,
    ``Bellman.RightPilot.solve_of_template,
    ``Bellman.RightPilot.valid_small,
    ``Bellman.RightPilot.project_cut,
    ``Bellman.RightPilot.physical_bound,
    ``Bellman.RightPilot.theta_cap,
    ``Bellman.RightPilot.template_lower_of_edge,
    ``Bellman.RightPilot.solve_of_edge_weights,
    ``Bellman.RightPilot.tied_traversal,
    ``Bellman.RightPilot.Selection.select_template,
    ``Bellman.RightPilot.moving_contacts,
    ``Bellman.RightPilot.moving_order,
    ``Bellman.RightPilot.moving_edge,
    ``Bellman.RightPilot.solve_of_weights,
    ``Bellman.RightPilot.coarse_weights,
    ``Bellman.RightPilot.tight_weights,
    ``Bellman.RightPilot.Loose.bounds,
    ``Bellman.RightPilot.middle_bounds,
    ``Bellman.RightPilot.fifteen_bound,
    ``Bellman.RightPilot.four_initial,
    ``Bellman.RightPilot.SmallDerivative.critical_neg,
    ``Bellman.RightPilot.small_valid,
    ``Bellman.RightPilot.Large.large_exists,
    ``Bellman.RightPilot.exact_below_event,
    ``Bellman.RightPilot.exact26_from_six_25,
    ``Bellman.RightPilot.solution_from_six_25,
    ``Bellman.RightPilot.ExtensionDeriv.yRoot_strictAntiOn,
    ``Bellman.RightPilot.Extension.bounds,
    ``Bellman.RightPilot.Extension.root_bounds,
    ``Bellman.RightPilot.Extension.lam2_nonpos_extended,
    ``Bellman.RightPilot.Refined.checked,
    ``Bellman.RightPilot.Refined.covered,
    ``Bellman.RightPilot.Refined.contacts,
    ``Bellman.RightPilot.Refined.mass_cap,
    ``Bellman.RightPilot.Refined.solve_of_certificates,
    ``Bellman.RightPilot.Refined.certified,
    ``Bellman.RightPilot.Refined.solve_of_angles,
    ``Bellman.RightPilot.Refined.coeff_boxes,
    ``Bellman.RightPilot.Refined.bounds,
    ``Bellman.RightPilot.RefinedSmallDerivative.critical_neg,
    ``Bellman.RightPilot.Refined.small_valid,
    ``Bellman.RightPilot.RefinedLarge.refined_large_exists,
    ``Bellman.RightPilot.exact_refined,
    ``Bellman.RightPilot.exact26_from_119_500,
    ``Bellman.RightPilot.solution_from_119_500,
    ``Bellman.RightPilot.Arc25.path_length,
    ``Bellman.RightPilot.Arc25.visited,
    ``Bellman.RightPilot.Arc25.escapes_of_cover,
    ``Bellman.RightPilot.Arc25.arc_score,
    ``Bellman.RightPilot.Arc25.all_angles,
    ``Bellman.RightPilot.Arc25.endAngle_spec,
    ``Bellman.RightPilot.Arc25.coordinates_contacts,
    ``Bellman.RightPilot.Arc25.balance,
    ``Bellman.RightPilot.Arc25.length_pairing,
    ``Bellman.RightPilot.Arc25.len_eq_mass,
    ``Bellman.RightPilot.Arc25.candidate_upper,
    ``Bellman.RightPilot.Arc25.GeoBox.geometry_sound,
    ``Bellman.RightPilot.Arc25.Geo.sound,
    ``Bellman.RightPilot.Arc25.Cell.upper,
    ``Bellman.RightPilot.Arc25.Atlas.checked,
    ``Bellman.RightPilot.Arc25.Atlas.covers,
    ``Bellman.RightPilot.Arc25.Atlas.upper,
    ``Bellman.RightPilot.Arc25.scalar_iff,
    ``Bellman.RightPilot.Arc25.SlopeBox.sin_sound,
    ``Bellman.RightPilot.Arc25.SlopeBox.sqrt_checked,
    ``Bellman.RightPilot.Arc25.newton_secant,
    ``Bellman.RightPilot.Arc25.root_criterion,
    ``Bellman.RightPilot.Arc25.residual_eval,
    ``Bellman.RightPilot.Arc25.Formula.sound,
    ``Bellman.RightPilot.Arc25.RowBounds.rows_root,
    ``Bellman.RightPilot.Arc25.Cell.rootCheck_sound,
    ``Bellman.RightPilot.Arc25.Cell.joinCheck_sound,
    ``Bellman.RightPilot.Arc25.third_positive,
    ``Bellman.RightPilot.Arc25.Atlas.branch_existsUnique,
    ``Bellman.RightPilot.Arc25.Atlas.selected_mem,
    ``Bellman.RightPilot.Arc25.Atlas.selected_upper,
    ``Bellman.RightPilot.Arc25.Atlas.selected_continuous,
    ``Bellman.RightPilot.Arc25.Atlas.arcLength_continuous,
    ``Bellman.RightPilot.Arc25.Atlas.arc_left,
    ``Bellman.RightPilot.Arc25.Atlas.arc_right,
    ``Bellman.RightPilot.Arc25.Atlas.shorter_upper,
    ``Bellman.RightPilot.Arc25.Atlas.value_le_min,
    ``Bellman.RightPilot.Arc25.Atlas.solves_of_min_lower,
    ``Bellman.RightPilot.Arc25.Atlas.value_lt_z_left,
    ``Bellman.RightPilot.Arc25.Atlas.crossing_exists,
    ``Bellman.RightPilot.Arc25.selected_profiles,
    ``Bellman.RightPilot.Arc25.selected_window,
    ``Bellman.RightPilot.Arc25.cutPrefix_bound_of_pairs,
    ``Bellman.RightPilot.Arc25.window_chain_lower,
    ``Bellman.RightPilot.Arc25.RootSlope.same_cell,
    ``Bellman.RightPilot.Arc25.Atlas.arc_lower_secant,
    ``Bellman.RightPilot.Arc25.totalLength_upper_secant,
    ``Bellman.RightPilot.Arc25.Atlas.unique_crossing,
    ``Bellman.RightPilot.Arc25.Atlas.crossing_spec,
    ``Bellman.RightPilot.Arc25.Atlas.shorter_eq,
    ``Bellman.RightPilot.Arc25.Atlas.strict_comparison,
    ``Bellman.RightPilot.Arc25.min_lengths_not_differentiable,
    ``Bellman.RightPilot.Arc25.value_not_differentiable_of_eq,
    ``Bellman.RightPilot.Arc25.totalLength_shared_upper_secant,
    ``Bellman.RightPilot.Arc25.Atlas.gap_growth,
    ``Bellman.RightPilot.Arc25.Atlas.shared_crossing,
    ``Bellman.RightPilot.Arc25.Atlas.shared_exclusions,
    ``Bellman.RightPilot.Arc25.thirdForm_eval,
    ``Bellman.RightPilot.Arc25.third_increase,
    ``Bellman.RightPilot.Arc25.Atlas.leg3_strict,
    ``Bellman.RightPilot.Arc25.Atlas.third_continuous,
    ``Bellman.RightPilot.Arc25.Atlas.third_left_negative,
    ``Bellman.RightPilot.Arc25.Atlas.third_right_positive,
    ``Bellman.RightPilot.Arc25.Atlas.third_tail_pos,
    ``Bellman.RightPilot.Arc25.Atlas.unique_onset,
    ``Bellman.RightPilot.Arc25.Atlas.onset_spec,
    ``Bellman.RightPilot.Arc25.Atlas.leg3_sign,
    ``Bellman.RightPilot.Arc25.Atlas.arc_from_onset,
    ``Bellman.RightPilot.Arc25.Atlas.arc_to_crossing,
    ``Bellman.RightPilot.Arc25.Atlas.value_le_arc,
    ``Bellman.RightPilot.Arc25.historicalMasks_count,
    ``Bellman.RightPilot.Arc25.allowedPairs_counts,
    ``Bellman.RightPilot.Arc25.allowedPair_iff,
    ``Bellman.RightPilot.Arc25.Order.prefix_mask,
    ``Bellman.RightPilot.Arc25.Order.historical_mask_witness,
    ``Bellman.RightPilot.Arc25.Gap.shared_chord,
    ``Bellman.RightPilot.Arc25.Gap.shared_cut,
    ``Bellman.RightPilot.Arc25.selected_cumulative,
    ``Bellman.RightPilot.Arc25.selected_atoms,
    ``Bellman.RightPilot.Arc25.Gap.atoms_balance,
    ``Bellman.RightPilot.Arc25.Gap.atoms_work,
    ``Bellman.RightPilot.Arc25.windowForce_score,
    ``Bellman.RightPilot.Arc25.selected_windowForce_prefix,
    ``Bellman.RightPilot.Arc25.Gap.chain_lower,
    ``Bellman.RightPilot.Arc25.cutPrefix_nested,
    ``Bellman.RightPilot.Arc25.cutPrefix_nested_compl,
    ``Bellman.RightPilot.Arc25.Gap.sum_before,
    ``Bellman.RightPilot.Arc25.Gap.trace_eval,
    ``Bellman.RightPilot.Arc25.Gap.before_enclosed,
    ``Bellman.RightPilot.Arc25.Gap.block_lower,
    ``Bellman.RightPilot.Arc25.cyclic_time_strip,
    ``Bellman.RightPilot.Arc25.cyclic_rank_cut,
    ``Bellman.RightPilot.Arc25.Gap.rank_before_iff,
    ``Bellman.RightPilot.Arc25.Gap.blockAt_of_rank,
    ``Bellman.RightPilot.Arc25.Gap.chronology_cut,
    ``Bellman.RightPilot.Arc25.Gap.atomic_bounds_of_support,
    ``Bellman.RightPilot.Arc25.Gap.score_of_support,
    ``Bellman.RightPilot.Arc25.Gap.ranked_circle,
    ``Bellman.RightPilot.Arc25.Gap.physical_block_lower,
    ``Bellman.RightPilot.Refined.lower_of_groups,
    ``Bellman.RightPilot.Arc25.Gap.refined_arc_lower,
    ``Bellman.RightPilot.Arc25.Atlas.mass_strictAntiOn,
    ``Bellman.RightPilot.Arc25.all_fixed,
    ``Bellman.RightPilot.Arc25.small_valid,
    ``Bellman.RightPilot.Arc25.Sweep.sweep_exists,
    ``Bellman.RightPilot.Arc25.exact_shared,
    ``Bellman.RightPilot.Arc25.exact_arc,
    ``Bellman.RightPilot.Arc25.exact_zigzag,
    ``Bellman.RightPilot.Arc25.both_at_crossing,
    ``Bellman.RightPilot.Arc25.value_not_differentiable,
    ``Bellman.RightPilot.solution_from_237_1000,
    ``Bellman.RightPilot.Arc25.Gap.wide_of_refined,
    ``Bellman.RightPilot.Arc25.Gap.wide_chord
  ]
  let mut state : Lean.CollectAxioms.State := {}
  for n in names do
    unless (env.checked.get.find? n).isSome do throwError "missing constant {n}"
    let (_, next) := ((Lean.CollectAxioms.collect n).run env).run state
    state := next
    for a in state.axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "nonstandard dependency {a} in {n}"
    IO.println s!"NAMED|{n}"
  IO.println s!"NAMED_UNION|{names.size}|{state.axioms}"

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
