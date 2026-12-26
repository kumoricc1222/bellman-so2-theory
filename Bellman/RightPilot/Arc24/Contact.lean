import Bellman.RightPilot.Arc24.Collapse
import Bellman.RightPilot.Arc24.ForceBridge
import Bellman.RightPilot.Arc24.Nondegenerate
import Bellman.RightPilot.Arc24.AngleBox

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24
open Arc25 Arc25.Atlas Continue25.Contact
noncomputable section

/-- At the force threshold the S25 root supplies a root of the
two S24 equations and a collapsed inserted segment. No S24 root
away from the threshold is assumed here. -/
theorem contact_root :
    let z := threshold
    let p := selected z 0
    let q := selected z 1
    let r := selected z 2
    let χ := incomingAngle p q
    χ ∈ Icc (3/10:ℝ) (8/25) ∧
    Equations.system z ![χ,r,0] = 0 ∧
    ‖inserted z p q r‖ = 1 ∧
    Contacts z (pointP p q) (pointB z p q) (pointC z p q r) (pointD z p q r)
      (rad25 z) r (endAngle z r) ∧
    ∃ v ell h : ℝ, 0 < v ∧ 0 < ell ∧ h = 0 ∧
      pointP p q = v • direction (pointP p q) ∧
      pointB z p q = (pointP p q + h • inserted z p q r) +
        ell • direction (pointB z p q - pointP p q) := by
  let z := threshold
  let p := selected z 0
  let q := selected z 1
  let r := selected z 2
  obtain ⟨hz,hr,hroot,hp,hq,hB⟩ := at_contact
  have hL : 0 < Real.sqrt (p*p+q*q) :=
    distance_pos (Ioo_subset_Icc_self threshold_spec.1)
  have hP : pointP p q ≠ 0 := by
    intro h
    have h0 : p = 0 := congrArg Complex.re h
    exact hp.ne h0
  have hdir := (angle_parameter p q hp.le hq.le hL).2
  refine ⟨selected_angle_bounds threshold_spec.1.1.le threshold_spec.1.2.le, ?_,
    force_at_threshold, projections hz hr hroot, collapsed_segments hP hB⟩
  apply Equations.force_zero_of_unit (p := p) (q := q) hz hr hdir force_at_threshold
  have hj := (force_jumps hz hr hroot).2
  have he :
      u r - (weight (legA z) (legB z) (legB z/legA z)
        (direction (pointP p q)) (u r) (u (endAngle z r)) : ℂ) * vq (legA z) (legB z) -
        (nu (legB z) (direction (pointP p q)) : ℂ) * j (legA z) (legB z) =
      direction (pointB z p q - pointP p q) := by
    dsimp only [z,p,q,r] at *
    linear_combination -hj
  exact (congrArg norm he).trans (unit_direction hB)

end
end Bellman.RightPilot.Arc24
