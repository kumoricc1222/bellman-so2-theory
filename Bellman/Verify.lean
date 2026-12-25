import Bellman.Common
import Bellman.Specialization.ClosedAngle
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
