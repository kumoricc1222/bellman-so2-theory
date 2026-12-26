import Bellman.RightPilot.Arc25.Contacts
import Bellman.RightPilot.Arc25.Balance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

def height (z r : ℝ) := Real.sqrt (1-z*(Real.cos r)^2)
def sinEnd (z r : ℝ) := legB z * height z r - legA z * legB z * Real.cos r
def cosEnd (z r : ℝ) := legA z * height z r + z * Real.cos r
def endAngle (z r : ℝ) := Real.arctan (sinEnd z r / cosEnd z r)
def rad25 (z : ℝ) := 1 / legA z
def pointP (p q : ℝ) : ℂ := ⟨p,q⟩
def by25 (z p q : ℝ) :=
  ((legB z)^2 - legA z - (legA z)^3*p + (legA z)^2*legB z*q) /
    (legB z*((legA z)^2-(legB z)^2))
def pointB (z p q : ℝ) : ℂ :=
  ⟨(-1-legB z*by25 z p q)/legA z, by25 z p q⟩
def pointD (z p q r : ℝ) : ℂ :=
  let a := legA z
  let b := legB z
  ⟨0, q + (p*(a*sinEnd z r-b*cosEnd z r)-a*rad25 z) /
    (a*cosEnd z r+b*sinEnd z r)⟩
def pointC (z p q r : ℝ) : ℂ :=
  pointP p q + ((legB z / legA z : ℝ) : ℂ)*Complex.I*(pointD z p q r-pointP p q)

private theorem n_dot (d : ℝ) (w : ℂ) :
    dot (n d) w = -Real.sin d*w.re - Real.cos d*w.im := by
  simp [dot,n,u,cis_re,cis_im,Real.cos_neg,Real.sin_neg,
    Complex.mul_re,Complex.mul_im]
  ring

/-- The chosen branch of the endpoint angle on the short arc. -/
theorem endAngle_spec {z r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    Real.cos (endAngle z r) = cosEnd z r ∧
    Real.sin (endAngle z r) = sinEnd z r ∧ endAngle z r ∈ Icc 0 r := by
  have ha := legA_pos (show z < 1 by linarith [hz.2])
  have hb := legB_pos hz.1
  have hab := legs_sq hz.1.le (show z ≤ 1 by linarith [hz.2])
  have hb2 := legB_sq hz.1.le
  have ha2 := legA_sq (show z ≤ 1 by linarith [hz.2])
  have hc : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hr.1, Real.pi_pos], by linarith [hr.2, Real.pi_gt_three]⟩
  have hh2 : (height z r)^2 = 1-z*(Real.cos r)^2 := by
    unfold height
    apply Real.sq_sqrt
    have hc1 := Real.cos_sq_le_one r
    nlinarith [mul_nonneg hz.1.le (show 0 ≤ 1-(Real.cos r)^2 by linarith)]
  have hh : 0 < height z r := by
    have hn := Real.sqrt_nonneg (1-z*(Real.cos r)^2)
    change 0 ≤ height z r at hn
    have hc1 := Real.cos_sq_le_one r
    nlinarith [mul_nonneg hz.1.le (show 0 ≤ 1-(Real.cos r)^2 by linarith), hz.2]
  have hdiff : 0 ≤ height z r - legA z * Real.cos r := by
    have he : (legA z * Real.cos r)^2 ≤ (height z r)^2 := by
      rw [mul_pow, ha2, hh2]
      nlinarith [Real.cos_sq_le_one r]
    nlinarith [mul_nonneg ha.le hc, hh]
  have hS : 0 ≤ sinEnd z r := by
    unfold sinEnd
    nlinarith [mul_nonneg hb.le hdiff]
  have hCs : 0 < cosEnd z r := by
    unfold cosEnd
    exact add_pos_of_pos_of_nonneg (mul_pos ha hh) (mul_nonneg hz.1.le hc)
  have hunit : (cosEnd z r)^2 + (sinEnd z r)^2 = 1 := by
    unfold cosEnd sinEnd
    calc
      _ = ((legA z)^2+(legB z)^2) *
          ((height z r)^2+(legB z)^2*(Real.cos r)^2) := by
            linear_combination
              -(2 * legA z * height z r * Real.cos r +
                (z+(legB z)^2)*(Real.cos r)^2) * hb2
      _ = 1 := by rw [hab, hh2, hb2]; ring
  have hsqr : Real.sqrt (1+(sinEnd z r / cosEnd z r)^2) = (cosEnd z r)⁻¹ := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (inv_nonneg.mpr hCs.le)).mp
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith only [hunit]
  have hcos : Real.cos (endAngle z r) = cosEnd z r := by
    rw [endAngle, Real.cos_arctan, hsqr]
    simp
  have hsin : Real.sin (endAngle z r) = sinEnd z r := by
    rw [endAngle, Real.sin_arctan, hsqr]
    field_simp
  have hnon : 0 ≤ endAngle z r := by
    unfold endAngle
    simpa only [Real.arctan_zero] using
      Real.arctan_le_arctan (div_nonneg hS hCs.le)
  have hle : endAngle z r ≤ r := by
    have hcr : Real.cos r ≤ cosEnd z r := by
      unfold cosEnd
      nlinarith [mul_nonneg ha.le hdiff]
    by_contra! hn
    have he : endAngle z r ∈ Icc (0:ℝ) Real.pi :=
      ⟨hnon, by have := Real.arctan_lt_pi_div_two (sinEnd z r / cosEnd z r)
                change endAngle z r < _ at this
                linarith [Real.pi_pos]⟩
    have := Real.strictAntiOn_cos
      (show r ∈ Icc (0:ℝ) Real.pi from ⟨hr.1, by linarith [hr.2, Real.pi_gt_three]⟩)
      he hn
    rw [hcos] at this
    linarith
  exact ⟨hcos, hsin, hnon, hle⟩

/-- The formulas give the atomic contacts and the final tangency. The initial
    tangency is precisely the remaining scalar root equation. -/
theorem coordinates_contacts {z p q r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1)
    (hroot : dot (n r) (pointB z p q - pointC z p q r) = rad25 z) :
    Contacts z (pointP p q) (pointB z p q) (pointC z p q r) (pointD z p q r)
      (rad25 z) r (endAngle z r) := by
  have ha := legA_pos (show z < 1 by linarith [hz.2])
  have hb := legB_pos hz.1
  have ha2 := legA_sq (show z ≤ 1 by linarith [hz.2])
  have hb2 := legB_sq hz.1.le
  have hg : (legA z)^2-(legB z)^2 ≠ 0 := by rw [ha2,hb2]; linarith [hz.2]
  obtain ⟨hcs, hss, _⟩ := endAngle_spec hz hr
  have hden : 0 < cosEnd z r + legB z / legA z * sinEnd z r := by
    rw [← hcs, ← hss]
    have hs := (endAngle_spec hz hr).2.2
    have hcpos : 0 < Real.cos (endAngle z r) := by
      rw [hcs]
      unfold cosEnd
      have hc := Real.cos_nonneg_of_mem_Icc
        (show r ∈ Icc (-(Real.pi/2)) (Real.pi/2) from
          ⟨by linarith [hr.1, Real.pi_pos], by linarith [hr.2, Real.pi_gt_three]⟩)
      have hh : 0 < height z r := by
        unfold height
        apply Real.sqrt_pos.2
        nlinarith [Real.cos_sq_le_one r, mul_nonneg hz.1.le
          (show 0 ≤ 1-(Real.cos r)^2 by linarith [Real.cos_sq_le_one r]), hz.2]
      exact add_pos_of_pos_of_nonneg (mul_pos ha hh) (mul_nonneg hz.1.le hc)
    have hsin : 0 ≤ Real.sin (endAngle z r) := Real.sin_nonneg_of_mem_Icc
      ⟨hs.1, by linarith [hs.2,hr.2,Real.pi_gt_three]⟩
    positivity
  have hden' : legA z * cosEnd z r + legB z * sinEnd z r ≠ 0 := by
    have he : legA z * cosEnd z r + legB z * sinEnd z r =
        legA z * (cosEnd z r + legB z / legA z * sinEnd z r) := by
      field_simp
      ring
    rw [he]
    exact ne_of_gt (mul_pos ha hden)
  refine ⟨rfl, ?_, ?_, rfl, rfl, hroot, ?_⟩
  · simp only [pointB]
    field_simp
    ring
  · simp only [pointB, pointP]
    unfold by25
    field_simp [ne_of_gt ha, ne_of_gt hb, hg]
    ring
  · rw [n_dot, hss, hcs]
    simp only [pointC, pointD, pointP, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    field_simp [hden', ne_of_gt ha]
    ring

end
end Bellman.RightPilot.Arc25
