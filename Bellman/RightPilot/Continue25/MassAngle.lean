import Bellman.RightPilot.Arc25.SharedProfiles
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25.MassAngle

private theorem ordered_error {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 7/100) (hst : s < t) :
    |(s-Real.sin s)-(t-Real.sin t)| ≤ (1/100:ℝ)*|Real.sin s-Real.sin t| := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hst
    Real.continuous_sin.continuousOn (fun x _ => Real.hasDerivAt_sin x)
  have h := (eq_div_iff (sub_ne_zero.mpr hst.ne')).mp he
  have hc0 : 0 ≤ c := hs.trans hc.1.le
  have hc1 : c ≤ 7/100 := hc.2.le.trans ht
  have hb : (100/101:ℝ) ≤ Real.cos c := by
    nlinarith only [Real.one_sub_sq_div_two_le_cos (x := c),
      pow_le_pow_left₀ hc0 hc1 2]
  have hu := Real.cos_le_one c
  have hp := sub_nonneg.mpr hst.le
  have h₁ : 0 ≤ Real.sin t-Real.sin s := by nlinarith only [h,hb,hp, mul_nonneg (show 0 ≤ Real.cos c by linarith) hp]
  have h₂ : 0 ≤ (t-Real.sin t)-(s-Real.sin s) := by
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hu) hp]
  have h₃ : (t-Real.sin t)-(s-Real.sin s) ≤ (1/100:ℝ)*(Real.sin t-Real.sin s) := by
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hb) hp]
  rw [abs_of_nonpos (by linarith only [h₂] : (s-Real.sin s)-(t-Real.sin t) ≤ 0),
      abs_of_nonpos (by linarith only [h₁] : Real.sin s-Real.sin t ≤ 0)]
  linarith only [h₃]

theorem angle_error {s t : ℝ} (hs : s ∈ Icc (0:ℝ) (7/100)) (ht : t ∈ Icc (0:ℝ) (7/100)) :
    |(s-Real.sin s)-(t-Real.sin t)| ≤ (1/100:ℝ)*|Real.sin s-Real.sin t| := by
  rcases lt_trichotomy s t with h | h | h
  · exact ordered_error hs.1 ht.2 h
  · subst t; simp
  · simpa only [abs_sub_comm] using ordered_error ht.1 hs.2 h

private theorem legB_lipschitz {z w : ℝ} (hz : 21/100 ≤ z) (hw : z ≤ w) :
    0 ≤ legB w - legB z ∧ legB w - legB z ≤ 2*(w-z) := by
  have hz0 : 0 ≤ z := by linarith
  have hw0 : 0 ≤ w := hz0.trans hw
  have a := legB_sq hz0
  have b := legB_sq hw0
  have c : (1/4:ℝ) ≤ legB z := by
    have : 0 ≤ legB z := Real.sqrt_nonneg z
    nlinarith
  have d : 0 ≤ legB w := Real.sqrt_nonneg _
  have e : legB z ≤ legB w := by
    have : 0 ≤ legB z := Real.sqrt_nonneg z
    nlinarith
  constructor
  · linarith
  · nlinarith only [a,b,hw,c,d, mul_nonneg (sub_nonneg.mpr e)
      (show 0 ≤ legB w+legB z-1/2 by linarith)]

theorem weighted_angle_error {z w s t : ℝ}
    (hz : 21/100 ≤ z) (hzw : z ≤ w) (hw : w ≤ 119/500)
    (hs : s ∈ Icc (0:ℝ) (7/100)) (ht : t ∈ Icc (0:ℝ) (7/100))
    (hd : |Real.sin s-Real.sin t| ≤ w-z) :
    |legB w*(t-Real.sin t)-legB z*(s-Real.sin s)| ≤ (1/50:ℝ)*(w-z) := by
  have h := angle_error ht hs
  have h' := angle_error hs (show (0:ℝ) ∈ Icc (0:ℝ) (7/100) by norm_num)
  simp only [Real.sin_zero, sub_zero] at h'
  have hsin : |Real.sin s| ≤ 1/2 := by
    have h0 : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1
      (by linarith [hs.2,Real.pi_gt_three])
    rw [abs_of_nonneg h0]
    linarith only [Real.sin_le hs.1, hs.2]
  have hsz : |s-Real.sin s| ≤ 1/200 := by linarith only [h',hsin]
  have hb := legB_lipschitz hz hzw
  have bw0 : 0 ≤ legB w := Real.sqrt_nonneg _
  have bw1 : legB w ≤ 1 := by
    have hw0 : 0 ≤ w := by linarith
    have := legB_sq hw0
    nlinarith
  have hdiff : |(t-Real.sin t)-(s-Real.sin s)| ≤ (1/100:ℝ)*(w-z) := by
    apply h.trans
    rw [abs_sub_comm (Real.sin t)]
    linarith only [hd]
  calc
    _ = |legB w*((t-Real.sin t)-(s-Real.sin s)) +
         (legB w-legB z)*(s-Real.sin s)| := by congr 1; ring
    _ ≤ |legB w| * |(t-Real.sin t)-(s-Real.sin s)| +
         |legB w-legB z| * |s-Real.sin s| := by
      rw [← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    _ ≤ (1/50:ℝ)*(w-z) := by
      rw [abs_of_nonneg bw0, abs_of_nonneg hb.1]
      have a := mul_le_mul_of_nonneg_left hdiff bw0
      have b := mul_le_mul_of_nonneg_right bw1 (show 0 ≤ (1/100:ℝ)*(w-z) by
        exact mul_nonneg (by norm_num) (sub_nonneg.mpr hzw))
      have c := mul_le_mul_of_nonneg_left hsz hb.1
      linarith only [a,b,c,hb.2]

end Bellman.RightPilot.Continue25.MassAngle
