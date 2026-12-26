import Bellman.RightPilot.Arc25.Length
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25

/-- Starting exactly at a tangent, retain the second-order cancellation.
A rectangular evaluation of the two scores separately loses it. -/
theorem tangent_score {z : ℝ} (hz : z < 1) {P B C D : ℂ} {ρ r s : ℝ}
    (c : Contacts z P B C D ρ r s) (x : ℝ) :
    score z (r+x) D B P =
      Real.cos x + legA z * dot (u r) (C-B) * Real.sin x := by
  have he : score z (r+x) D (onArc C ρ (r+x)) P = 1 := by
    rw [c.center,c.radius]; exact arc_score hz P D _
  have hn : dot (n (r+x)) (n (r+x)) = 1 := by
    rw [dot_self]; simp [n,u,norm_mul]
  have i : dot (n (r+x)) (B-C) =
      Real.cos x * dot (n r) (B-C) + Real.sin x * dot (u r) (C-B) := by
    simp only [dot,n,u,cis_re,cis_im,Real.cos_neg,Real.sin_neg,Real.cos_add,Real.sin_add,
      Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      Complex.sub_re,Complex.sub_im]
    ring
  rw [c.touchB,dot_sub] at i
  have ha : legA z * ρ = 1 := by rw [c.radius]; field_simp [(legA_pos hz).ne']
  rw [score,onArc,dot_sub,dot_sub,dot_add,dot_smul,hn] at he
  rw [score,dot_sub,dot_sub]
  linear_combination he + legA z * i + (Real.cos x - 1) * ha

private theorem tangent_lower {x k : ℝ} (hx : x ∈ Icc (0:ℝ) (13/50))
    (hk : x ≤ (19/10)*k) : 1 ≤ Real.cos x + k*Real.sin x := by
  have hc : 9/10 ≤ Real.cos x := by
    nlinarith only [Real.one_sub_sq_div_two_le_cos (x := x),
      pow_le_pow_left₀ hx.1 hx.2 2]
  have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1
    (by linarith only [hx.2,Real.pi_gt_three])
  have hk' : 0 ≤ k := by linarith only [hk,hx.1]
  have e := mul_le_mul_of_nonneg_right hc hk'
  have d : Real.sin x ≤ (1+Real.cos x)*k := by
    linarith only [Real.sin_le hx.1,hk,e]
  apply le_of_mul_le_mul_left _ (show 0 < 1+Real.cos x by linarith only [hc])
  nlinarith only [mul_le_mul_of_nonneg_right d hs,Real.sin_sq_add_cos_sq x]

theorem exit_right {z : ℝ} (hz : z < 1) {P B C D : ℂ} {ρ r s : ℝ}
    (c : Contacts z P B C D ρ r s) (hr : r ∈ Icc (0:ℝ) (13/50))
    (h : 13/50-r ≤ (19/10)*(legA z * dot (u r) (C-B))) :
    1 ≤ score z (13/50) D B P := by
  have he := tangent_score hz c (13/50-r)
  rw [add_sub_cancel] at he
  rw [he]
  exact tangent_lower ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩ h

theorem exit_left {z : ℝ} (hz : z < 1) {P B C D : ℂ} {ρ r s : ℝ}
    (c : Contacts z P B C D ρ r s)
    (h : 0 ≤ (legB z * P.re-legA z * P.im)*Real.cos r -
             (legB z * P.im+legA z * P.re)*Real.sin r) :
    1 ≤ score z r D B 0 := by
  have e := c.touch hz c.touchB
  rw [score_harmonic] at e ⊢
  simp only [sub_zero,Complex.sub_re,Complex.sub_im] at e ⊢
  linarith only [h,e]

end Bellman.RightPilot.Arc25
