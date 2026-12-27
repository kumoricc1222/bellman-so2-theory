import Bellman.RightPilot.Arc24.Prefix
import Bellman.RightPilot.Arc24.Candidate
import Bellman.RightPilot.Arc24.Left.Signs

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.MassCap
open Arc25 Frame
noncomputable section

private local instance : Add Formula := ⟨Formula.add⟩
private local instance : Sub Formula := ⟨Formula.sub⟩
private local instance : Mul Formula := ⟨Formula.mul⟩
private local instance : Inv Formula := ⟨Formula.inv⟩

-- Replace the terminal angle by its sine in the arc-length contribution.
open private lam sn b a from Bellman.RightPilot.Arc24.Prefix in
def term : Formula := lam + .sin (.coord 1) * b⁻¹ + (.coord 2 - sn) * a⁻¹

open private lam_eval lam sn b a hh cr from Bellman.RightPilot.Arc24.Prefix in
theorem term_eval {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    term.eval ![z,χ,r,0] = price z χ r + atom z χ +
      (r - Real.sin (endAngle z r)) / legA z := by
  have h2 : (![z,χ,r,0] : Fin 4 → ℝ) 2 = r := rfl
  have hs : sn.eval ![z,χ,r,0] = sinEnd z r := by
    simp only [sn,a,b,hh,cr,Formula.eval,Matrix.cons_val_zero,h2,sinEnd,height,legA,legB]
    ring_nf
  change lam.eval ![z,χ,r,0] + Real.sin χ * (b.eval ![z,χ,r,0])⁻¹ +
    (r - sn.eval ![z,χ,r,0]) * (a.eval ![z,χ,r,0])⁻¹ = _
  rw [lam_eval hz hr, hs, ← (endAngle_spec hz hr).2.1]
  simp only [a,b,Formula.eval,Matrix.cons_val_zero,legA,legB,price,atom,nu,U,
    Matrix.cons_val_one,Real.sin_neg,div_eq_mul_inv]
  ring

theorem term_upper {z : ℝ} (hz : z ∈ Joined.interval) :
    Joined.mass z ≤ term.eval ![z,Joined.χ z,Joined.r z,0] := by
  obtain ⟨hz',hr⟩ := Joined.ranges hz
  rw [term_eval (χ := Joined.χ z) (r := Joined.r z) hz' hr]
  unfold Joined.mass Joined.s
  have hs := Real.sin_le (show 0 ≤ endAngle z (Joined.r z) from (Joined.arc_order hz).1.le)
  have ha := (legA_pos (by linarith only [hz'.2] : z < 1)).le
  exact add_le_add_left (div_le_div_of_nonneg_right (sub_le_sub_left hs _) ha) _

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
theorem right_checked : Band.decreasing term = some true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
theorem left_checked : Left.decreasing term = some true := by decide +kernel

end
end Bellman.RightPilot.Arc24.MassCap
