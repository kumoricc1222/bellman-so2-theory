import Bellman.RightPilot.Arc24.Junction
import Bellman.RightPilot.Arc24.Directions
import Bellman.RightPilot.Arc24.Linear
import Bellman.RightPilot.Arc24.Atomic
import Bellman.RightPilot.Arc24.Center

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24
open Arc25 Continue25.Contact
noncomputable section

/-- The unknowns are the first segment, the inserted segment, and the
segment to B. The vertical endpoint is eliminated using the last tangency. -/
def configuration (z χ r : ℝ) (x : ℝ × ℝ × ℝ) : Prop :=
  Linear.Solves (Frame.U χ) (Frame.W z χ r) (Frame.Z₀ z) (Frame.Z₁ z (Frame.V z χ r))
    (Frame.V z χ r) (Frame.C₀ z r) (Frame.C₁ z r (Frame.U χ)) (n r) (rad25 z)
    x.1 x.2.1 x.2.2

private theorem reduce_collapsed {z p q r χ v ℓ : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1)
    (hc : Contacts z (pointP p q) (pointB z p q) (pointC z p q r) (pointD z p q r)
      (rad25 z) r (endAngle z r))
    (hp : pointP p q = v • Frame.U χ)
    (hb : pointB z p q = pointP p q + ℓ • Frame.V z χ r) :
    configuration z χ r (v,0,ℓ) := by
  have hq := (Frame.atomic_iff hz hb).mp ⟨hc.first,hc.second⟩
  have hp' : p = v*(Frame.U χ).re := by
    simpa only [pointP,Complex.smul_re,smul_eq_mul] using congrArg Complex.re hp
  have hq' : q = v*(Frame.U χ).im := by
    simpa only [pointP,Complex.smul_im,smul_eq_mul] using congrArg Complex.im hp
  have hcenter : pointC z p q r = Frame.C₀ z r + v • Frame.C₁ z r (Frame.U χ) := by
    rw [hp',hq']
    exact Frame.center_eq hz hr
  constructor
  · change v • Frame.U χ + (0:ℝ) • Frame.W z χ r = _
    rw [zero_smul, add_zero, ← hp]
    exact hq
  · change dot (Frame.Z₀ z + ℓ • (Frame.Z₁ z (Frame.V z χ r) + Frame.V z χ r) -
      Frame.C₀ z r - v • Frame.C₁ z r (Frame.U χ)) (n r) = _
    rw [smul_add, ← add_assoc, ← hq, ← hb, sub_sub, ← hcenter]
    rw [dot_comm]
    exact hc.touchB

/-- At the same parameter and the very same selected pair, the original
S25 positions solve the three reduced contact equations with h = 0. -/
theorem collapsed_configuration :
    ∃ v ℓ : ℝ, 0 < v ∧ 0 < ℓ ∧
      configuration threshold (Band.selected threshold 0) (Band.selected threshold 1)
        (v,0,ℓ) := by
  rw [Band.at_threshold]
  let z := threshold
  let p := Atlas.selected z 0
  let q := Atlas.selected z 1
  let r := Atlas.selected z 2
  let χ := incomingAngle p q
  obtain ⟨hz,hr,hroot,hp,hq,_⟩ := at_contact
  have hL : 0 < Real.sqrt (p*p+q*q) := distance_pos (Ioo_subset_Icc_self threshold_spec.1)
  have hu : Frame.U χ = direction (pointP p q) := (angle_parameter p q hp.le hq.le hL).2
  have hv : Frame.V z χ r = direction (pointB z p q - pointP p q) := by
    unfold Frame.V
    rw [hu]
    have hj := (force_jumps hz hr hroot).2
    dsimp only [z,p,q,r] at *
    linear_combination -hj
  obtain ⟨_,_,_,hc,v,ℓ,h,hvpos,hℓpos,hh,hP,hB⟩ := contact_root
  subst h
  rw [zero_smul, add_zero] at hB
  refine ⟨v,ℓ,hvpos,hℓpos,reduce_collapsed (χ := χ) hz hr hc ?_ ?_⟩
  · rw [hu]
    exact hP
  · change pointB z p q = pointP p q + ℓ • Frame.V z χ r
    rw [hv]
    exact hB

end
end Bellman.RightPilot.Arc24
