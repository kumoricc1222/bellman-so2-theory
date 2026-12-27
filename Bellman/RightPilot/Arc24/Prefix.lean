import Bellman.RightPilot.Arc24.Directions
import Bellman.RightPilot.Arc25.Expr

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Prefix
open Arc25 Frame
noncomputable section

/-- The force on the gap after q and before J in the unsplit path. -/
def force (z χ r : ℝ) : ℂ :=
  u r - (weight (legA z) (legB z) (legB z / legA z) (U χ) (u r)
    (u (endAngle z r)) : ℂ) * vq (legA z) (legB z)

def gap (z χ r : ℝ) : ℝ := ‖force z χ r‖ ^ 2 - 1

private local instance : Add Formula := ⟨Formula.add⟩
private local instance : Sub Formula := ⟨Formula.sub⟩
private local instance : Neg Formula := ⟨Formula.neg⟩
private local instance : Mul Formula := ⟨Formula.mul⟩
private local instance : Inv Formula := ⟨Formula.inv⟩

private def a : Formula := .sqrt (.sub (.lit 1) (.coord 0))
private def b : Formula := .sqrt (.coord 0)
private def cr : Formula := .cos (.coord 2)
private def sr : Formula := .sin (.coord 2)
private def hh : Formula := .sqrt (.sub (.lit 1) (.mul (.coord 0) (.mul cr cr)))
private def cs : Formula := .add (.mul a hh) (.mul (.coord 0) cr)
private def sn : Formula := .sub (.mul b hh) (.mul (.mul a b) cr)
private def lam : Formula :=
  cs - (b * a⁻¹) * (sr - sn) + .cos (.coord 1) - a * (.sin (.coord 1) * b⁻¹)
private def fx : Formula := cr - lam * (b*b)
private def fy : Formula := -sr - lam * (a*b)

/-- Expression for the squared norm excess of the gap force. -/
def term : Formula := fx*fx + fy*fy - .lit 1

private theorem lam_eval {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    lam.eval ![z,χ,r,0] = weight (legA z) (legB z) (legB z / legA z)
      (U χ) (u r) (u (endAngle z r)) := by
  have h2 : (![z,χ,r,0] : Fin 4 → ℝ) 2 = r := rfl
  obtain ⟨hc,hs,_⟩ := endAngle_spec hz hr
  simp only [lam,cs,sn,hh,cr,sr,a,b,Formula.eval,Matrix.cons_val_zero,
    Matrix.cons_val_one, h2, weight,kappa,eta,nu,U,u,
    cis_re,cis_im,Real.cos_neg,Real.sin_neg,hc,hs,cosEnd,sinEnd,height,
    legA,legB,div_eq_mul_inv]
  ring_nf

set_option maxHeartbeats 1500000 in
theorem term_eval {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    term.eval ![z,χ,r,0] = gap z χ r := by
  have h2 : (![z,χ,r,0] : Fin 4 → ℝ) 2 = r := rfl
  rw [gap, Complex.sq_norm, Complex.normSq_apply]
  simp only [term,fx,fy,Formula.eval,lam_eval hz hr,cr,sr,a,b,
    Matrix.cons_val_zero, h2]
  simp only [force, u, cis_re,cis_im,Real.cos_neg,Real.sin_neg, vq,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,legA,legB]
  ring

theorem gap_le_iff (z χ r : ℝ) : gap z χ r ≤ 0 ↔ ‖force z χ r‖ ≤ 1 := by
  unfold gap
  have hn := norm_nonneg (force z χ r)
  constructor <;> intro h <;> nlinarith

/-- Restoring the second atom gives the tail after J. -/
theorem force_eq (z χ r : ℝ) :
    force z χ r = V z χ r + (nu (legB z) (U χ) : ℂ) * j (legA z) (legB z) := by
  unfold force V
  ring

end
end Bellman.RightPilot.Arc24.Prefix

