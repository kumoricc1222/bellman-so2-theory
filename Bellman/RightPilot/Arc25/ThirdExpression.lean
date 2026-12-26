import Bellman.RightPilot.Arc25.System
import Bellman.RightPilot.Arc25.Residual
import Bellman.RightPilot.Arc25.Upper

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

private local instance : Add Formula := ⟨Formula.add⟩
private local instance : Sub Formula := ⟨Formula.sub⟩
private local instance : Neg Formula := ⟨Formula.neg⟩
private local instance : Mul Formula := ⟨Formula.mul⟩

/-- The third segment length in coordinates z, p, q, r. -/
def thirdForm : Formula :=
  let z := Formula.coord 0
  let p := Formula.coord 1
  let q := Formula.coord 2
  let r := Formula.coord 3
  let one := Formula.lit 1
  let a := Formula.sqrt (one-z)
  let b := Formula.sqrt z
  let t := b * Formula.inv a
  let cr := Formula.cos r
  let sr := Formula.sin r
  let H := Formula.sqrt (one-z*cr*cr)
  let by' := (b*b-a-a*a*a*p+a*a*b*q) * Formula.inv (b*(a*a-b*b))
  let bx := (-(one)-b*by') * Formula.inv a
  let cx := p+t*((one+p*b*cr)*Formula.inv H)
  let cy := q-t*p
  cr*(cx-bx)-sr*(cy-by')

theorem thirdForm_eval {z p q r : ℝ} (_hz : z ∈ Ioo (0:ℝ) (1/2))
    (_hr : r ∈ Icc (0:ℝ) 1) : thirdForm.eval ![z,p,q,r] = third z p q r := by
  have h : (pointD z p q r).re = 0 := rfl
  have hc : (pointC z p q r).re = p + (legB z / legA z) *
      ((1+p*legB z*Real.cos r)/height z r) := by
    simp only [pointC,pointP,Complex.add_re,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,terminal_y _hz,h]
    ring
  have hd : (pointC z p q r).im = q - (legB z / legA z)*p := by
    simp only [pointC,pointP,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,h]
    ring
  have hb : (pointB z p q).re = (-1-legB z*by25 z p q)/legA z := rfl
  have hb' : (pointB z p q).im = by25 z p q := rfl
  simp only [thirdForm,Formula.eval,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  unfold third dot
  simp only [u,cis_re,cis_im,Real.cos_neg,Real.sin_neg,Complex.sub_re,
    Complex.sub_im,hc,hd,hb,hb']
  unfold by25 height legA legB
  norm_num only [Rat.cast_one]
  have hh : 1 - z * Real.cos r * Real.cos r = 1 - z * (Real.cos r * Real.cos r) := by ring
  rw [hh]
  simp only [div_eq_mul_inv,pow_succ]
  ring

end
end Bellman.RightPilot.Arc25
