import Bellman.RightPilot.Arc25.Expr
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds

open Set Bellman.SO2 Bellman.RightPilot.Arc25
namespace Bellman.RightPilot.Arc24.Equations

noncomputable section

private local instance : Add Formula := ⟨Formula.add⟩
private local instance : Sub Formula := ⟨Formula.sub⟩
private local instance : Neg Formula := ⟨Formula.neg⟩
private local instance : Mul Formula := ⟨Formula.mul⟩

/-- The two squared-norm residuals in the S24 frame. -/
def force (z χ r : ℝ) : Fin 2 → ℝ :=
  let a := Real.sqrt (1-z)
  let b := Real.sqrt z
  let t := b * a⁻¹
  let cr := Real.cos r
  let sr := Real.sin r
  let H := Real.sqrt (1-z*cr*cr)
  let S := b*H-a*b*cr
  let Cs := a*H+z*cr
  let x := -Real.cos χ
  let y := -Real.sin χ
  let dx := cr-Cs
  let dy := -sr+S
  let wx := x+dx-t*dy
  let wy := y+dy+t*dx
  let η := -x
  let ν := -y*b⁻¹
  let κ := Cs-t*(sr-S)
  let lam := κ+η-a*ν
  let vx := cr-lam*z-ν*a
  let vy := -sr-lam*(a*b)-ν*b
  ![wx*wx+wy*wy-1, vx*vx+vy*vy-1]

/-- The third equation constrains the extra coordinate to zero. -/
def system (z : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![force z (x 0) (x 1) 0, force z (x 0) (x 1) 1, x 2]

/-- Coordinates are z, χ, r, and the auxiliary variable, respectively. -/
def residual : Fin 3 → Formula :=
  let z := Formula.coord 0
  let χ := Formula.coord 1
  let r := Formula.coord 2
  let e := Formula.coord 3
  let one := Formula.lit 1
  let a := Formula.sqrt (one-z)
  let b := Formula.sqrt z
  let t := b * Formula.inv a
  let cr := Formula.cos r
  let sr := Formula.sin r
  let H := Formula.sqrt (one-z*cr*cr)
  let S := b*H-a*b*cr
  let Cs := a*H+z*cr
  let x := -(Formula.cos χ)
  let y := -(Formula.sin χ)
  let dx := cr-Cs
  let dy := -sr+S
  let wx := x+dx-t*dy
  let wy := y+dy+t*dx
  let η := -x
  let ν := -y*Formula.inv b
  let κ := Cs-t*(sr-S)
  let lam := κ+η-a*ν
  let vx := cr-lam*z-ν*a
  let vy := -sr-lam*(a*b)-ν*b
  ![wx*wx+wy*wy-one, vx*vx+vy*vy-one, e]

theorem residual_eval (z χ r e : ℝ) (i : Fin 3) :
    (residual i).eval ![z,χ,r,e] = system z ![χ,r,e] i := by
  fin_cases i <;>
    simp [residual, Formula.eval, system, force, div_eq_mul_inv]

theorem system_zero_iff (z χ r e : ℝ) :
    system z ![χ,r,e] = 0 ↔
      force z χ r 0 = 0 ∧ force z χ r 1 = 0 ∧ e = 0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
  · rintro ⟨h₀,h₁,h₂⟩
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂

/-- The square root and cosine denominator used to recover the endpoint
angle are positive throughout the indicated real domain. -/
theorem denominators_pos {z r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    0 < 1-z*Real.cos r*Real.cos r ∧
      0 < Real.sqrt (1-z) * Real.sqrt (1-z*Real.cos r*Real.cos r) + z*Real.cos r := by
  have hc : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three,hr.1],by linarith [Real.pi_gt_three,hr.2]⟩
  have hc2 : (Real.cos r)^2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq r, sq_nonneg (Real.sin r)]
  have h := mul_le_mul_of_nonneg_left hc2 hz.1.le
  have hH : 0 < 1-z*Real.cos r*Real.cos r := by nlinarith [hz.2]
  exact ⟨hH,add_pos (mul_pos (Real.sqrt_pos.2 (by linarith [hz.2]))
    (Real.sqrt_pos.2 hH)) (mul_pos hz.1 hc)⟩

end
end Bellman.RightPilot.Arc24.Equations
