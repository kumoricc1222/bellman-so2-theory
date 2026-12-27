import Bellman.RightPilot.Arc24.Candidate

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Coordinates
open Arc25 Frame

private local instance : Add Formula := ⟨Formula.add⟩
private local instance : Sub Formula := ⟨Formula.sub⟩
private local instance : Neg Formula := ⟨Formula.neg⟩
private local instance : Mul Formula := ⟨Formula.mul⟩
private local instance : Inv Formula := ⟨Formula.inv⟩

/-- Scalar coordinates of the three straight endpoints and the final height. -/
private def raw {α : Type} [Add α] [Mul α] [Inv α] [Sub α] [Neg α]
    (one z χ r v h ell : α) (sqrt sin cos : α → α) : Fin 7 → α :=
  let a := sqrt (one-z)
  let b := sqrt z
  let t := b*a⁻¹
  let cr := cos r
  let sr := sin r
  let H := sqrt (one-z*cr*cr)
  let S := b*H-a*b*cr
  let Cs := a*H+z*cr
  let x := -(cos χ)
  let y := -(sin χ)
  let wx := x + ((cr-Cs)+t*(-(-sr-(-S))))
  let wy := y + ((-sr-(-S))+t*(cr-Cs))
  let ν := -y*b⁻¹
  let lam := Cs-t*(sr-S)+(-x)-a*ν
  let vx := cr-lam*z-ν*a
  let vy := -sr-lam*(a*b)-ν*b
  let d0 := -(a⁻¹)*(Cs+t*S)⁻¹
  let d1 := y+x*((S-t*Cs)*(Cs+t*S)⁻¹)
  let px := v*x
  let py := v*y
  let qx := px+h*wx
  let qy := py+h*wy
  ![px,py,qx,qy,qx+ell*vx,qy+ell*vy,d0+v*d1]

private def coords : Fin 7 → Formula :=
  raw (.lit 1) (.coord 0) (.coord 1) (.coord 2)
    Segments.vTerm Length.signed Segments.ellTerm Formula.sqrt Formula.sin Formula.cos

def px := coords 0
def py := coords 1
def qx := coords 2
def qy := coords 3
def bx := coords 4
def byCoord := coords 5
def dy := coords 6

noncomputable section

private theorem raw_eval (z χ r : ℝ) (v h ell : Formula) (i : Fin 7) :
    (raw (.lit 1) (.coord 0) (.coord 1) (.coord 2) v h ell
      Formula.sqrt Formula.sin Formula.cos i).eval ![z,χ,r,0] =
      raw 1 z χ r (v.eval ![z,χ,r,0]) (h.eval ![z,χ,r,0]) (ell.eval ![z,χ,r,0])
        Real.sqrt Real.sin Real.cos i := by
  fin_cases i <;> simp [raw, Formula.eval]

open private cc ss a b t h pd0 pd1 pu pv pw u_eq w_eq v_eq
  t_eq cc_eq ss_eq h_eq lam kap et nu' from Bellman.RightPilot.Arc24.Frame

private theorem d0_eq (z r : ℝ) : d₀ z r = pd0 z r := by
  rw [d₀,pd0,rad25,cc_eq,ss_eq,t_eq,one_div,div_eq_mul_inv]
  rfl

private theorem d1_eq (z χ r : ℝ) : d₁ z r (U χ) = pd1 z χ r := by
  rw [d₁,pd1,cc_eq,ss_eq,t_eq,div_eq_mul_inv (sinEnd z r - _)]
  rfl

set_option maxHeartbeats 3000000 in
private theorem raw_real {z χ r v h ell : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) (i : Fin 7) :
    raw 1 z χ r v h ell Real.sqrt Real.sin Real.cos i =
      (![ (v • U χ).re, (v • U χ).im,
        (v • U χ + h • W z χ r).re, (v • U χ + h • W z χ r).im,
        (v • U χ + h • W z χ r + ell • V z χ r).re,
        (v • U χ + h • W z χ r + ell • V z χ r).im,
        d₀ z r + v*d₁ z r (U χ)] : Fin 7 → ℝ) i := by
  rw [d1_eq, d0_eq, u_eq, w_eq hz hr, v_eq hz hr]
  fin_cases i <;>
    simp [raw, pu, pw, pv, pd0, pd1, cc, ss, t, a, b, h_eq, height,
      lam, kap, et, nu', Complex.smul_re, Complex.smul_im,
      Complex.add_re, Complex.add_im, smul_eq_mul, pow_two, mul_assoc]

set_option maxHeartbeats 3000000 in
theorem values {z : ℝ} (hz : z ∈ Joined.interval) :
    let arg := ![z, Joined.χ z, Joined.r z, 0]
    px.eval arg = (Joined.P z).re ∧ py.eval arg = (Joined.P z).im ∧
    qx.eval arg = (Joined.Q z).re ∧ qy.eval arg = (Joined.Q z).im ∧
    bx.eval arg = (Joined.B z).re ∧ byCoord.eval arg = (Joined.B z).im ∧
    dy.eval arg = (Joined.D z).im := by
  obtain ⟨hz',hr⟩ := Joined.ranges hz
  have hd : 0 < Length.den z (Joined.χ z) (Joined.r z) := Joined.den_pos hz
  have hc : contacts z (Joined.χ z) (Joined.r z)
      (Joined.v z, Joined.h z, Joined.ell z) (Joined.d z) := Joined.lengths_spec hz
  have hx : configuration z (Joined.χ z) (Joined.r z)
      (Joined.v z, Joined.h z, Joined.ell z) := ((contacts_iff hz' hr).mp hc).1
  obtain ⟨hv,hh,he⟩ := Segments.lengths_eval hz' hr hd hx
  change (Segments.vTerm).eval ![z,Joined.χ z,Joined.r z,0] = Joined.v z at hv
  change Length.signed.eval ![z,Joined.χ z,Joined.r z,0] = Joined.h z at hh
  change Segments.ellTerm.eval ![z,Joined.χ z,Joined.r z,0] = Joined.ell z at he
  have hD : (Joined.D z).im = d₀ z (Joined.r z) + Joined.v z * d₁ z (Joined.r z) (U (Joined.χ z)) :=
    ((contacts_iff hz' hr).mp hc).2
  have hi (i : Fin 7) : (coords i).eval ![z,Joined.χ z,Joined.r z,0] =
      (![ (Joined.P z).re, (Joined.P z).im, (Joined.Q z).re, (Joined.Q z).im,
        (Joined.B z).re, (Joined.B z).im, (Joined.D z).im] : Fin 7 → ℝ) i := by
    unfold coords
    rw [raw_eval, hv, hh, he, raw_real (χ := Joined.χ z) (r := Joined.r z) hz' hr]
    simp only [Joined.P, Joined.Q, Joined.B, hD]
  exact ⟨hi 0, hi 1, hi 2, hi 3, hi 4, hi 5, hi 6⟩

end
end Bellman.RightPilot.Arc24.Coordinates
