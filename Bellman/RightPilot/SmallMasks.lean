import Bellman.RightPilot.Adaptive

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot

/-- The masks in each group differ only in zero-force labels. -/
theorem small_mask_1792 (z σ : ℝ) (n : ℂ) (w : Fin 5 → ℝ) :
    aePrefixForce z σ n w 3840 = aePrefixForce z σ n w 1792 ∧
    aePrefixForce z σ n w 7936 = aePrefixForce z σ n w 1792 ∧
    aePrefixForce z σ n w 3584 = aePrefixForce z σ n w 1536 ∧
    aePrefixForce z σ n w 7680 = aePrefixForce z σ n w 1536 := by
  simp [aePrefixForce, Fin.sum_univ_succ, aeSource, Nat.testBit]

theorem small_mask_zero_complement (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) (n : ℂ) (w : Fin 5 → ℝ)
    (h : w 1 = w 2) (h' : w 3 = w 4) :
    aePrefixForce z 0 n w 31 = - aePrefixForce z 0 n w 1792 := by
  simp [aePrefixForce, Fin.sum_univ_succ, aeSource, Nat.testBit, ← h, ← h']
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, cis_re, cis_im,
      Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two] <;>
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring] <;>
    simp only [Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two, S28.theta_sin hz, S28.theta_cos hz] <;> ring_nf <;> nlinarith only [legs_sq hz.1.le hz.2.le, congrArg (fun x : ℝ => w 0 * n.re * x) (legs_sq hz.1.le hz.2.le), congrArg (fun x : ℝ => w 0 * n.im * x) (legs_sq hz.1.le hz.2.le)]

/-- Polynomial identity behind the unit norm at the zero-angle contact. -/
theorem small_unit_polynomial (a b y d : ℝ) (hab : a^2 + b^2 = 1) :
    (a*d - b^2*y)^2 + b^2*(a*y+d)^2 = d^2 + b^2*y^2 := by
  linear_combination (d^2 + b^2*y^2) * hab

/-- Unit norm of the zero-angle vector in scalar coordinates. -/
theorem small_unit_scalar (a b y d A e t : ℝ)
    (hab : a^2 + b^2 = 1) (hb : b ≠ 0) (hA : A ≠ 0)
    (hAA : A^2 = d^2 + b^2*y^2)
    (he : e = (a*d - b^2*y)/(b*A))
    (ht : t = b*(a*y+d)/A + a*e) :
    (e-a*t)^2 + (b*t)^2 = 1 := by
  have hcoord : (e-a*t)^2 + (b*t)^2 =
      b^2 * (e^2 + ((a*y+d)/A)^2) := by
    rw [ht]
    linear_combination ((b*((a*y+d)/A)+a*e)^2-e^2) * hab
  rw [hcoord]
  have he' : b * e = (a*d - b^2*y)/A := by
    rw [he]
    field_simp [hb, hA] <;> ring
  calc
    b^2 * (e^2 + ((a*y+d)/A)^2) = (b*e)^2 + (b*((a*y+d)/A))^2 := by ring
    _ = 1 := by
      rw [he']
      field_simp [hb, hA] <;> ring
      nlinarith only [small_unit_polynomial a b y d hab, hAA]

end Bellman.RightPilot