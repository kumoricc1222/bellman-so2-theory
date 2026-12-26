import Bellman.RightPilot.Arc24.Equations
import Bellman.RightPilot.Continue25.ContactEquality

open Set Bellman.SO2 Bellman.RightPilot.Arc25
namespace Bellman.RightPilot.Arc24.Equations

noncomputable section

set_option maxHeartbeats 3000000 in
/-- The two unit tail forces give the two S24 scalar root equations. -/
theorem force_zero_of_unit {z p q r χ : ℝ}
    (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (hv : (⟨-Real.cos χ, -Real.sin χ⟩ : ℂ) = direction (pointP p q))
    (hw : ‖qProfile (pointP p q) (legB z/legA z) r (endAngle z r)‖ = 1)
    (hu : ‖u r - (weight (legA z) (legB z) (legB z/legA z)
        (direction (pointP p q)) (u r) (u (endAngle z r)) : ℂ) * vq (legA z) (legB z) -
        (nu (legB z) (direction (pointP p q)) : ℂ) * j (legA z) (legB z)‖ = 1) :
    system z ![χ,r,0] = 0 := by
  obtain ⟨hc,hs,_⟩ := endAngle_spec hz hr
  rw [system_zero_iff]
  refine ⟨?_,?_,rfl⟩
  · change ‖direction (pointP p q) +
        turn (legB z/legA z) (u r - u (endAngle z r))‖ = 1 at hw
    rw [← hv] at hw
    have hw' : ‖(⟨-Real.cos χ, -Real.sin χ⟩ : ℂ) +
        turn (legB z/legA z) (u r - u (endAngle z r))‖^2 = 1 := by rw [hw]; norm_num
    calc
      force z χ r 0 = ‖(⟨-Real.cos χ, -Real.sin χ⟩ : ℂ) +
          turn (legB z/legA z) (u r - u (endAngle z r))‖^2 - 1 := by
            simp only [force, Matrix.cons_val_zero, Complex.sq_norm, Complex.normSq_apply, turn, u, cis_re, cis_im,
              Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg, hc, hs]
            simp only [cosEnd, sinEnd, height, legA, legB, pow_two (Real.cos r), div_eq_mul_inv, mul_assoc]
            ring
      _ = 0 := by rw [hw']; norm_num
  · rw [← hv] at hu
    have hu' : ‖u r - (weight (legA z) (legB z) (legB z/legA z)
        (⟨-Real.cos χ, -Real.sin χ⟩ : ℂ) (u r) (u (endAngle z r)) : ℂ) * vq (legA z) (legB z) -
        (nu (legB z) (⟨-Real.cos χ, -Real.sin χ⟩ : ℂ) : ℂ) * j (legA z) (legB z)‖^2 = 1 := by
      rw [hu]; norm_num
    calc
      force z χ r 1 = ‖u r - (weight (legA z) (legB z) (legB z/legA z)
          (⟨-Real.cos χ, -Real.sin χ⟩ : ℂ) (u r) (u (endAngle z r)) : ℂ) * vq (legA z) (legB z) -
          (nu (legB z) (⟨-Real.cos χ, -Real.sin χ⟩ : ℂ) : ℂ) * j (legA z) (legB z)‖^2 - 1 := by
            simp only [force, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.sq_norm, Complex.normSq_apply, weight, kappa, eta, nu,
              vq, j, u, cis_re, cis_im, Complex.sub_re, Complex.sub_im,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Real.cos_neg, Real.sin_neg, hc, hs]
            simp only [cosEnd, sinEnd, height, legA, legB, Real.sq_sqrt hz.1.le,
              pow_two (Real.cos r), div_eq_mul_inv, mul_assoc]
            ring
      _ = 0 := by rw [hu']; norm_num

end
end Bellman.RightPilot.Arc24.Equations
