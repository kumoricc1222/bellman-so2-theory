import Bellman.RightPilot.Arc24.LengthFormula
import Bellman.RightPilot.Arc24.Linear
import Bellman.RightPilot.Arc24.Atomic
import Bellman.RightPilot.Arc24.Center
import Bellman.RightPilot.Arc24.Directions

open Set Bellman.SO2 Bellman.RightPilot.Arc25
namespace Bellman.RightPilot.Arc24.Frame

noncomputable section

private def a (z : ℝ) := Real.sqrt (1-z)
private def b (z : ℝ) := Real.sqrt z
private def t (z : ℝ) := b z * (a z)⁻¹
private def h (z r : ℝ) := Real.sqrt (1-z*Real.cos r*Real.cos r)
private def ss (z r : ℝ) := b z*h z r-a z*b z*Real.cos r
private def cc (z r : ℝ) := a z*h z r+z*Real.cos r
private def pu (χ : ℝ) : ℂ := ⟨-Real.cos χ,-Real.sin χ⟩
private def pw (z χ r : ℝ) : ℂ :=
  ⟨-Real.cos χ + ((Real.cos r-cc z r) + t z*(-(-Real.sin r-(-ss z r)))),
   -Real.sin χ + ((-Real.sin r-(-ss z r)) + t z*(Real.cos r-cc z r))⟩
private def kap (z r : ℝ) := cc z r-t z*(Real.sin r-ss z r)
private def et (χ : ℝ) := -(-Real.cos χ)
private def nu' (z χ : ℝ) := -(-Real.sin χ)*(b z)⁻¹
private def lam (z χ r : ℝ) := kap z r+et χ-a z*nu' z χ
private def pv (z χ r : ℝ) : ℂ :=
  ⟨Real.cos r-lam z χ r*z-nu' z χ*a z,
   -Real.sin r-lam z χ r*(a z*b z)-nu' z χ*b z⟩
private def pz0 (z : ℝ) : ℂ := ⟨-1,(a z-1)*(b z)⁻¹⟩
private def pz1 (z : ℝ) (v : ℂ) : ℂ :=
  ⟨-z*v.re-a z*b z*v.im,-a z*a z*a z*(b z)⁻¹*v.re-z*v.im⟩
private def pd0 (z r : ℝ) := -(a z)⁻¹*(cc z r+t z*ss z r)⁻¹
private def pd1 (z χ r : ℝ) :=
  -Real.sin χ + (-Real.cos χ)*((ss z r-t z*cc z r)*(cc z r+t z*ss z r)⁻¹)
private def pc0 (z r : ℝ) : ℂ := ⟨-t z*pd0 z r,z-z⟩
private def pc1 (z χ r : ℝ) : ℂ :=
  ⟨-Real.cos χ+t z*(-(pd1 z χ r-(-Real.sin χ))),
   -Real.sin χ+t z*((z-z)-(-Real.cos χ))⟩
private def pn (r : ℝ) : ℂ := ⟨-Real.sin r,-Real.cos r⟩

private theorem h_eq (z r : ℝ) : h z r = height z r := by
  simp only [h, height, pow_two, mul_assoc]
private theorem ss_eq {z : ℝ} (r : ℝ) : ss z r = sinEnd z r := by
  simp only [ss, b, h_eq, a, sinEnd, legA, legB]
private theorem cc_eq {z : ℝ} (r : ℝ) : cc z r = cosEnd z r := by
  simp only [cc, a, h_eq, cosEnd, legA]
private theorem t_eq (z : ℝ) : t z = legB z/legA z := rfl

private theorem u_eq (χ : ℝ) : U χ = pu χ := rfl

private theorem w_eq {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) : W z χ r = pw z χ r := by
  obtain ⟨hc,hs,_⟩ := endAngle_spec hz hr
  apply Complex.ext <;>
    simp only [W, U, pw, turn, u, cis_re, cis_im, Real.cos_neg, Real.sin_neg,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, hc, hs, ← cc_eq, ← ss_eq, ← t_eq] <;> ring

private theorem v_eq {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) : V z χ r = pv z χ r := by
  obtain ⟨hc,hs,_⟩ := endAngle_spec hz hr
  apply Complex.ext <;>
    simp only [V, U, pv, lam, kap, et, nu', t, a, b, cc_eq, ss_eq, weight,
      kappa, eta, nu, u, cis_re, cis_im, Real.cos_neg, Real.sin_neg,
      hc, hs, vq, j, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      legA, legB, div_eq_mul_inv, Real.sq_sqrt hz.1.le] <;> ring

private theorem z0_eq (z : ℝ) : Z₀ z = pz0 z := by
  simp only [Z₀, pz0, a, b, legA, legB, div_eq_mul_inv]
private theorem z1_eq (z : ℝ) (v : ℂ) : Z₁ z v = pz1 z v := by
  apply Complex.ext <;>
    simp only [Z₁, pz1, a, b, legA, legB, div_eq_mul_inv, pow_succ, pow_zero, one_mul] <;> ring
private theorem c0_eq (z r : ℝ) : C₀ z r = pc0 z r := by
  simp only [C₀, d₀, pc0, pd0, rad25, ← cc_eq, ← ss_eq, ← t_eq]
  apply Complex.ext <;>
    simp only [t, a, b, legA, legB, div_eq_mul_inv, one_mul] <;> ring
private theorem c1_eq (z χ r : ℝ) : C₁ z r (U χ) = pc1 z χ r := by
  simp only [C₁, d₁, pc1, pd1, U, ← cc_eq, ← ss_eq, ← t_eq]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, div_eq_mul_inv] <;> ring
private theorem n_eq (r : ℝ) : n r = pn r := by
  apply Complex.ext <;>
    simp only [n, pn, u, cis_re, cis_im, Real.cos_neg, Real.sin_neg,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im] <;> ring
private theorem rho_eq (z : ℝ) : rad25 z = (a z)⁻¹ := by
  simp only [rad25, a, legA, one_div]

/-- The scalar numerator is the oriented-area expression in the physical frame. -/
theorem num_eq {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    Length.num z χ r = Linear.numer (U χ) (Z₀ z) (Z₁ z (V z χ r))
      (V z χ r) (C₀ z r) (C₁ z r (U χ)) (n r) (rad25 z) := by
  rw [c1_eq, u_eq, v_eq hz hr, z0_eq, z1_eq, c0_eq, n_eq, rho_eq]
  rfl

/-- The scalar denominator agrees with the frame determinant. -/
theorem den_eq {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    Length.den z χ r = Linear.denom (U χ) (W z χ r) (Z₁ z (V z χ r))
      (V z χ r) (C₁ z r (U χ)) (n r) := by
  rw [c1_eq, u_eq, w_eq hz hr, v_eq hz hr, z1_eq, n_eq]
  rfl

end
end Bellman.RightPilot.Arc24.Frame
