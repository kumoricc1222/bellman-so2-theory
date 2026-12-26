import Bellman.RightPilot.Arc25.Harmonic
import Bellman.RightPilot.Arc25.Balance

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

/-- A unit-circle profile in the S25 frame. -/
def profile (V W : ℂ) (δ : ℝ) : ℂ := V + W * u δ

theorem profile_sq (V W : ℂ) (δ : ℝ) :
    ‖profile V W δ‖^2 = ‖V‖^2 + ‖W‖^2 +
      2 * ((V.re * W.re + V.im * W.im) * Real.cos δ +
           (V.re * W.im - V.im * W.re) * Real.sin δ) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, profile, u, cis_re, cis_im,
    Real.cos_neg, Real.sin_neg, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]
  have h := Real.sin_sq_add_cos_sq δ
  nlinarith only [h]

/-- Endpoints of a short arc control the entire profile when its constant
squared-norm term is at least one. -/
theorem profile_bound {V W : ℂ} {l r δ : ℝ}
    (ha : 1 ≤ ‖V‖^2 + ‖W‖^2) (hd : r-l < Real.pi)
    (hl : l ≤ δ) (hr : δ ≤ r)
    (h₁ : ‖profile V W l‖ ≤ 1) (h₂ : ‖profile V W r‖ ≤ 1) :
    ‖profile V W δ‖ ≤ 1 := by
  have h₁' : ‖profile V W l‖^2 ≤ 1 := by nlinarith [norm_nonneg (profile V W l)]
  have h₂' : ‖profile V W r‖^2 ≤ 1 := by nlinarith [norm_nonneg (profile V W r)]
  rw [profile_sq] at h₁' h₂'
  have a : 0 ≤ -2*(V.re*W.re+V.im*W.im)*Real.cos l +
      (-2*(V.re*W.im-V.im*W.re))*Real.sin l := by linarith
  have b : 0 ≤ -2*(V.re*W.re+V.im*W.im)*Real.cos r +
      (-2*(V.re*W.im-V.im*W.re))*Real.sin r := by linarith
  have h := harmonic_lower (A := -2*(V.re*W.re+V.im*W.im))
    (B := -2*(V.re*W.im-V.im*W.re)) (m := 0) le_rfl ⟨hl,hr⟩ hd a b
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one]
  rw [profile_sq]
  -- Use the endpoint bound with its constant term.
  have h' := harmonic_lower (A := -2*(V.re*W.re+V.im*W.im))
    (B := -2*(V.re*W.im-V.im*W.re)) (m := ‖V‖^2+‖W‖^2-1)
    (by linarith) ⟨hl,hr⟩ hd (by linarith) (by linarith)
  linarith

theorem q_profile_constant (t : ℝ) : 1 ≤ ‖(-(1+(t:ℂ)*Complex.I) : ℂ)‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  nlinarith [sq_nonneg t]

theorem x_profile_sq (κ t δ : ℝ) :
    ‖profile (κ:ℂ) ((t:ℂ)*Complex.I) δ‖^2 = κ^2+t^2+2*κ*t*Real.sin δ := by
  rw [profile_sq]
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem x_profile_bound {κ t l r δ : ℝ} (hk : 0 ≤ κ) (ht : 0 ≤ t)
    (hl : 0 ≤ l) (hr : r ≤ Real.pi/2) (hδ : l ≤ δ) (hδr : δ ≤ r)
    (h : ‖profile (κ:ℂ) ((t:ℂ)*Complex.I) r‖ ≤ 1) :
    ‖profile (κ:ℂ) ((t:ℂ)*Complex.I) δ‖ ≤ 1 := by
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ δ) hr hδr
  have hh : ‖profile (κ:ℂ) ((t:ℂ)*Complex.I) r‖^2 ≤ 1 := by
    nlinarith [norm_nonneg (profile (κ:ℂ) ((t:ℂ)*Complex.I) r)]
  rw [x_profile_sq] at hh
  have hh' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*κ*t by positivity)
  have hsq : ‖profile (κ:ℂ) ((t:ℂ)*Complex.I) δ‖^2 ≤ 1^2 := by
    rw [x_profile_sq]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

end
end Bellman.RightPilot.Arc25
