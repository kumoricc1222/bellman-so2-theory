import Bellman.RightPilot.Arc24.Directions
import Bellman.RightPilot.Arc24.Equations
import Bellman.RightPilot.Arc24.Branch

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Frame
open Arc25

noncomputable section
set_option maxHeartbeats 3000000

private theorem force₀_eq {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    Equations.force z χ r 0 = ‖W z χ r‖^2 - 1 := by
  obtain ⟨hc,hs,_⟩ := endAngle_spec hz hr
  simp only [Equations.force, Matrix.cons_val_zero, W, U, Complex.sq_norm,
    Complex.normSq_apply, turn, u, cis_re, cis_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Real.cos_neg, Real.sin_neg, hc, hs]
  simp only [cosEnd, sinEnd, height, legA, legB, pow_two (Real.cos r),
    div_eq_mul_inv, mul_assoc]
  ring

private theorem force₁_eq {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    Equations.force z χ r 1 = ‖V z χ r‖^2 - 1 := by
  obtain ⟨hc,hs,_⟩ := endAngle_spec hz hr
  simp only [Equations.force, Matrix.cons_val_one, Matrix.cons_val_zero,
    V, U, Complex.sq_norm, Complex.normSq_apply, weight, kappa, eta, nu,
    vq, j, u, cis_re, cis_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Real.cos_neg, Real.sin_neg, hc, hs]
  simp only [cosEnd, sinEnd, height, legA, legB, Real.sq_sqrt hz.1.le,
    pow_two (Real.cos r), div_eq_mul_inv, mul_assoc]
  ring

/-- The two scalar equations are exactly the unit conditions on the two tails. -/
theorem force_iff_unit {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    (Equations.force z χ r 0 = 0 ∧ Equations.force z χ r 1 = 0) ↔
      ‖W z χ r‖ = 1 ∧ ‖V z χ r‖ = 1 := by
  rw [force₀_eq hz hr, force₁_eq hz hr]
  constructor
  · rintro ⟨h₀,h₁⟩
    exact ⟨by nlinarith only [h₀, norm_nonneg (W z χ r)],
      by nlinarith only [h₁, norm_nonneg (V z χ r)]⟩
  · rintro ⟨h₀,h₁⟩
    simp only [h₀,h₁,one_pow,sub_self,and_self]

theorem unit_U (χ : ℝ) : ‖U χ‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  change Real.sqrt ((-Real.cos χ)*(-Real.cos χ)+(-Real.sin χ)*(-Real.sin χ)) = 1
  rw [show (-Real.cos χ)*(-Real.cos χ)+(-Real.sin χ)*(-Real.sin χ) = 1 by
    nlinarith only [Real.sin_sq_add_cos_sq χ]]
  exact Real.sqrt_one

end
end Bellman.RightPilot.Arc24.Frame

namespace Bellman.RightPilot.Arc24.Band
open Arc25

/-- All three signed segment directions on the checked branch are unit vectors. -/
theorem unit_directions {z : ℝ} (hz : z ∈ interval) :
    ‖Frame.U (selected z 0)‖ = 1 ∧
    ‖Frame.W z (selected z 0) (selected z 1)‖ = 1 ∧
    ‖Frame.V z (selected z 0) (selected z 1)‖ = 1 := by
  have hd := domain.mp (spec hz).1
  have hz' : z ∈ Ioo (0:ℝ) (1/2) :=
    ⟨lt_of_lt_of_le (by norm_num) hz.1, lt_of_le_of_lt hz.2 (by norm_num)⟩
  have hr : selected z 1 ∈ Icc (0:ℝ) 1 :=
    Icc_subset_Icc (by norm_num) (by norm_num) hd.2.1
  exact ⟨Frame.unit_U _, (Frame.force_iff_unit hz' hr).mp
    ⟨(forces hz).1, (forces hz).2.1⟩⟩

end Bellman.RightPilot.Arc24.Band
