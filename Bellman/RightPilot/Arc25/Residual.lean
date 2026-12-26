import Bellman.RightPilot.Arc25.Expr
import Bellman.RightPilot.Arc25.System

open Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

private local instance : Add Formula := ⟨Formula.add⟩
private local instance : Sub Formula := ⟨Formula.sub⟩
private local instance : Neg Formula := ⟨Formula.neg⟩
private local instance : Mul Formula := ⟨Formula.mul⟩

/-- Syntax for the three scalar residuals, in coordinates z, p, q, r. -/
def residual : Fin 3 → Formula :=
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
  let l := Formula.sqrt (p*p+q*q)
  let m := Formula.sqrt ((bx-p)*(bx-p)+(by'-q)*(by'-q))
  let vx := (bx-p)*Formula.inv m
  let vy := (by'-q)*Formula.inv m
  let i := vx-cr
  let j := vy+sr
  ![-sr*(bx-cx)-cr*(by'-cy)-Formula.inv a,
    p*Formula.inv l-vx+(a*a*i-a*a*a*Formula.inv b*j)*Formula.inv (a*a-b*b) +
      (cr+t*sr-H*Formula.inv a),
    q*Formula.inv l-vy+(-a*b*i+a*a*j)*Formula.inv (a*a-b*b)-sr]

theorem residual_eval (z p q r : ℝ) (i : Fin 3) :
    (residual i).eval ![z,p,q,r] = scalarF z p q r i := by
  fin_cases i <;>
    simp [residual, Formula.eval, scalarF, legA, legB, height, pointB, by25,
      div_eq_mul_inv, pow_succ] <;> ring_nf <;> simp

end
end Bellman.RightPilot.Arc25
