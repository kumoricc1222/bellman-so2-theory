import Bellman.RightPilot.Arc24.Frame

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Segments
open Arc25 Frame

private local instance : Add Formula := ⟨Formula.add⟩
private local instance : Sub Formula := ⟨Formula.sub⟩
private local instance : Neg Formula := ⟨Formula.neg⟩
private local instance : Mul Formula := ⟨Formula.mul⟩
private local instance : Inv Formula := ⟨Formula.inv⟩

/-- Projection coefficients for the last two straight segments. For the
incoming tangent first cancel the common term v U in B and C. -/
private def raw {α : Type} [Add α] [Mul α] [Inv α] [Sub α] [Neg α]
    (one zero z χ r : α) (sqrt sin cos : α → α) : Fin 6 → α :=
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
  let ν := -y * b⁻¹
  let lam := Cs-t*(sr-S)+(-x)-a*ν
  let vx := cr-lam*z-ν*a
  let vy := -sr-lam*(a*b)-ν*b
  let d0 := -(a⁻¹)*(Cs+t*S)⁻¹
  let d1 := y+x*((S-t*Cs)*(Cs+t*S)⁻¹)
  let cx := -t*d0
  let cy := z-z
  let ex := x+t*(-(d1-y))
  let ey := y+t*((z-z)-x)
  ![cx*cr+cy*(-sr), wx*cr+wy*(-sr), vx*cr+vy*(-sr),
    (ex-x)*cr+(ey-y)*(-sr),
    (zero-cx)*Cs+(d0-cy)*(-S), (zero-ex)*Cs+(d1-ey)*(-S)]

def coeff : Fin 6 → Formula :=
  raw (.lit 1) (.lit 0) (.coord 0) (.coord 1) (.coord 2) Formula.sqrt Formula.sin Formula.cos

noncomputable section

private theorem raw_eval (z χ r : ℝ) (i : Fin 6) :
    (coeff i).eval ![z,χ,r,0] = raw 1 0 z χ r Real.sqrt Real.sin Real.cos i := by
  fin_cases i <;> simp [coeff,raw,Formula.eval]

def projected (z χ r : ℝ) : Fin 6 → ℝ :=
  ![dot (C₀ z r) (u r), dot (W z χ r) (u r), dot (V z χ r) (u r),
    dot (C₁ z r (U χ) - U χ) (u r),
    dot ((⟨0,d₀ z r⟩ : ℂ) - C₀ z r) (u (endAngle z r)),
    dot ((⟨0,d₁ z r (U χ)⟩ : ℂ) - C₁ z r (U χ)) (u (endAngle z r))]

open private cc ss a b t pd0 pd1 pc0 pc1 pu pv pw c0_eq c1_eq u_eq w_eq v_eq
  t_eq cc_eq ss_eq from Bellman.RightPilot.Arc24.Frame

private theorem us_eq {z r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1) :
    u (endAngle z r) = (⟨cc z r,-ss z r⟩ : ℂ) := by
  obtain ⟨hc,hs,_⟩ := endAngle_spec hz hr
  apply Complex.ext <;> simp only [u,cis_re,cis_im,Real.cos_neg,Real.sin_neg,hc,hs,cc_eq,ss_eq]

private theorem ur_eq (r : ℝ) : u r = (⟨Real.cos r,-Real.sin r⟩ : ℂ) := by
  apply Complex.ext <;> simp only [u,cis_re,cis_im,Real.cos_neg,Real.sin_neg]

private theorem d0_eq (z r : ℝ) : d₀ z r = pd0 z r := by
  rw [d₀,pd0,rad25,cc_eq,ss_eq,t_eq,one_div,div_eq_mul_inv]
  rfl

private theorem d1_eq (z χ r : ℝ) : d₁ z r (U χ) = pd1 z χ r := by
  rw [d₁,pd1,cc_eq,ss_eq,t_eq,div_eq_mul_inv (sinEnd z r - _)]
  rfl

set_option maxHeartbeats 3000000 in
theorem coeff_eval {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (i : Fin 6) : (coeff i).eval ![z,χ,r,0] = projected z χ r i := by
  rw [raw_eval]
  unfold projected
  rw [c1_eq, d1_eq, d0_eq, u_eq, w_eq hz hr, v_eq hz hr, c0_eq, us_eq hz hr, ur_eq]
  fin_cases i <;> rfl

end
end Bellman.RightPilot.Arc24.Segments
