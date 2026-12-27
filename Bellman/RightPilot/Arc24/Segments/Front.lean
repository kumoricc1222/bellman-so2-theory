import Bellman.RightPilot.Arc24.Original
import Bellman.RightPilot.Arc24.Segments.Factors
import Bellman.RightPilot.Arc24.Secants

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Band
open Arc25 Frame
noncomputable section

private local instance : Add Formula := ⟨Formula.add⟩
private local instance : Sub Formula := ⟨Formula.sub⟩
private local instance : Neg Formula := ⟨Formula.neg⟩
private local instance : Mul Formula := ⟨Formula.mul⟩
private local instance : Inv Formula := ⟨Formula.inv⟩

private def plus {α : Type*} [Add α] (x y : α × α) : α × α :=
  (x.1+y.1,x.2+y.2)
private def minus {α : Type*} [Sub α] (x y : α × α) : α × α :=
  (x.1-y.1,x.2-y.2)
private def scale {α : Type*} [Mul α] (a : α) (x : α × α) : α × α :=
  (a*x.1,a*x.2)
private def dotP {α : Type*} [Add α] [Mul α] (x y : α × α) : α :=
  x.1*y.1+x.2*y.2
private def crossP {α : Type*} [Sub α] [Mul α] (x y : α × α) : α :=
  x.1*y.2-x.2*y.1
private def rot {α : Type*} [Neg α] (x : α × α) : α × α := (-x.2,x.1)

/- The straight-line computation uses the same operation order as Length.parts. -/
private def frontParts {α : Type*} [Add α] [Sub α] [Neg α] [Mul α] [Inv α]
    (one z χ r : α) (sqrt sin cos : α → α) : α × α :=
  let zero := z-z
  let a := sqrt (one-z)
  let b := sqrt z
  let t := b*a⁻¹
  let ρ := a⁻¹
  let cr := cos r
  let sr := sin r
  let H := sqrt (one-z*cr*cr)
  let S := b*H-a*b*cr
  let Cs := a*H+z*cr
  let u := (-cos χ,-sin χ)
  let ur := (cr,-sr)
  let us := (Cs,-S)
  let du := minus ur us
  let w := plus u (plus du (scale t (rot du)))
  let η := -u.1
  let ν := -u.2*b⁻¹
  let κ := Cs-t*(sr-S)
  let lam := κ+η-a*ν
  let u2 := minus (minus ur (scale lam (z,a*b))) (scale ν (a,b))
  let n := (-sr,-cr)
  let Z0 := (-one,(a-one)*b⁻¹)
  let Z1 := (-z*u2.1-a*b*u2.2,-a*a*a*b⁻¹*u2.1-z*u2.2)
  let d0 := -ρ*(Cs+t*S)⁻¹
  let d1 := u.2+u.1*((S-t*Cs)*(Cs+t*S)⁻¹)
  let C0 := (-t*d0,zero)
  let C1 := plus u (scale t (rot (minus (zero,d1) u)))
  let vN := crossP Z1 w*(ρ+dotP C0 n-dotP Z0 n) + crossP Z0 w*dotP (plus Z1 u2) n
  let eN := crossP Z0 w*dotP C1 n + crossP u w*(ρ+dotP C0 n-dotP Z0 n)
  (vN,eN)

def vFormula : Formula :=
  (frontParts (.lit 1) (.coord 0) (.coord 1) (.coord 2) Formula.sqrt Formula.sin Formula.cos).1
def ellFormula : Formula :=
  (frontParts (.lit 1) (.coord 0) (.coord 1) (.coord 2) Formula.sqrt Formula.sin Formula.cos).2

open private pu pw pv pz0 pz1 pc0 pc1 pn a u_eq w_eq v_eq z0_eq z1_eq c0_eq c1_eq n_eq rho_eq
  from Bellman.RightPilot.Arc24.Frame

theorem v_eval {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    vFormula.eval ![z,χ,r,0] = Linear.vNumer (W z χ r) (Z₀ z) (Z₁ z (V z χ r))
      (V z χ r) (C₀ z r) (n r) (rad25 z) := by
  rw [w_eq hz hr, v_eq hz hr, z0_eq, z1_eq, c0_eq, n_eq, rho_eq]
  simp only [vFormula, frontParts, plus, minus, scale, dotP, crossP, rot, Formula.eval,
    Linear.vNumer, Linear.det2, Bellman.SO2.dot, Complex.add_re, Complex.add_im,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Rat.cast_one]
  rfl

theorem ell_eval {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    ellFormula.eval ![z,χ,r,0] = Linear.ellNumer (U χ) (W z χ r) (Z₀ z)
      (C₀ z r) (C₁ z r (U χ)) (n r) (rad25 z) := by
  rw [c1_eq, u_eq, w_eq hz hr, z0_eq, c0_eq, n_eq, rho_eq]
  simp only [ellFormula, frontParts, plus, minus, scale, dotP, crossP, rot, Formula.eval,
    Linear.ellNumer, Linear.det2, Bellman.SO2.dot,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Rat.cast_one]
  rfl

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

theorem v_check : positive vFormula = true := by decide +kernel
theorem ell_check : positive ellFormula = true := by decide +kernel

/-- Both front lengths are strictly positive on the entire signed extension. -/
theorem front_positive {z v h ℓ : ℝ} (hz : z ∈ interval)
    (hx : fits z (v,h,ℓ)) : 0 < v ∧ 0 < ℓ := by
  obtain ⟨hz',hr⟩ := ranges hz
  have hv := positive_sound v_check hz
  have he := positive_sound ell_check hz
  have hv' : 0 < Linear.vNumer (W z (selected z 0) (selected z 1)) (Z₀ z)
      (Z₁ z (V z (selected z 0) (selected z 1))) (V z (selected z 0) (selected z 1))
      (C₀ z (selected z 1)) (n (selected z 1)) (rad25 z) := by
    simpa only [arg, v_eval hz' hr] using hv
  have he' : 0 < Linear.ellNumer (U (selected z 0)) (W z (selected z 0) (selected z 1))
      (Z₀ z) (C₀ z (selected z 1)) (C₁ z (selected z 1) (U (selected z 0)))
      (n (selected z 1)) (rad25 z) := by
    simpa only [arg, ell_eval hz' hr] using he
  have hd := den_pos hz
  unfold denominator at hd
  rw [Frame.den_eq hz' hr] at hd
  change Linear.Solves _ _ _ _ _ _ _ _ _ v h ℓ at hx
  rw [← Linear.v_equation hx] at hv'
  rw [← Linear.ell_equation hx] at he'
  exact ⟨pos_of_mul_pos_left hv' hd.le, pos_of_mul_pos_left he' hd.le⟩

end
end Bellman.RightPilot.Arc24.Band
