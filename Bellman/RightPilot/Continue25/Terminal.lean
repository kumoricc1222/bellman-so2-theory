import Bellman.RightPilot.Arc25.ProfileBox
import Bellman.RightPilot.Arc25.System

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25
open Arc25
noncomputable section

/-- Rationalize the horizontal component of the turn.  Subtracting the
two nearly equal cosines as independent intervals loses the sign. -/
def tangent (a b c s h : ℝ) := b*a⁻¹ - s*(a*(a*c+h))⁻¹

private theorem turn_factor {a b c s h : ℝ} (ha : 0 < a) (hd : 0 < a*(a*c+h))
    (he : h^2 - (a*c)^2 = s^2) :
    c + b/a*s - h/a = s * tangent a b c s h := by
  have hd' : 0 < a*c+h := pos_of_mul_pos_right hd ha.le
  unfold tangent
  field_simp
  linear_combination -(a^2) * he

private theorem disk_factor {p q L s U : ℝ} (hl : 0 < L) (hL : L^2 = p*p+q*q)
    (hs : 0 ≤ s) (h : 2*(p*U-q)+L*s*(U*U+1) ≤ 0) :
    (L⁻¹*p+s*U)^2 + (L⁻¹*q + -s)^2 ≤ 1^2 := by
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl.le hs) h
  field_simp
  apply (div_le_one (sq_pos_of_pos hl)).mpr
  nlinarith only [h₁,hL]

/-- The unit disk condition at the terminal cut in scalar coordinates.
The sine factor is nonnegative, including a possible zero-length arc. -/
theorem terminal_disk {z p q r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1)
    (hl : 0 < Real.sqrt (p*p+q*q))
    (hd : 0 < legA z * (legA z * Real.cos r + height z r))
    (hf : let U := tangent (legA z) (legB z) (Real.cos r) (Real.sin r) (height z r)
          2*(p*U-q) + Real.sqrt (p*p+q*q)*Real.sin r*(U*U+1) ≤ 0) :
    ‖qProfile (pointP p q) (legB z/legA z) r (endAngle z r)‖ ≤ 1 := by
  have ha := legA_pos (by linarith only [hz.2] : z < 1)
  have he : (height z r)^2 - (legA z * Real.cos r)^2 = (Real.sin r)^2 := by
    have hc := mul_le_mul_of_nonneg_left (Real.cos_sq_le_one r) hz.1.le
    rw [height,Real.sq_sqrt (by linarith only [hc,hz.2]),mul_pow,
      legA_sq (by linarith only [hz.2])]
    nlinarith only [Real.sin_sq_add_cos_sq r]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hr.1
    (by linarith only [hr.2,Real.pi_gt_three])
  have hL := Real.sq_sqrt (show 0 ≤ p*p+q*q by nlinarith [sq_nonneg p,sq_nonneg q])
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [qProfile,turning hz hr, turn_factor ha hd he, Complex.sq_norm,Complex.normSq_apply]
  simp only [direction,pointP,Complex.add_re,Complex.add_im,Complex.smul_re,
    Complex.smul_im,smul_eq_mul,Complex.norm_def,Complex.normSq_apply]
  simpa only [pow_two] using disk_factor hl hL hs hf

end
end Bellman.RightPilot.Continue25
