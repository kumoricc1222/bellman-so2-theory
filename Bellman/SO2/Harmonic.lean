import Bellman.SO2.PathLength

/-! A harmonic function stays above a nonnegative common endpoint bound on a short arc. -/

open Set

namespace Bellman.SO2

theorem harmonic_lower {A B m l r t : ℝ} (hm : 0 ≤ m) (ht : t ∈ Icc l r)
    (hlen : r-l < Real.pi)
    (hl : m ≤ A * Real.cos l + B * Real.sin l)
    (hr : m ≤ A * Real.cos r + B * Real.sin r) :
    m ≤ A * Real.cos t + B * Real.sin t := by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with he | hlt
  · have h' := le_antisymm (ht.2.trans he.ge) ht.1
    simpa only [h'] using hl
  let u := Real.sin (r-t)
  let v := Real.sin (t-l)
  let d := Real.sin (r-l)
  have h₁ : 0 ≤ u := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [ht.2])
    (by linarith only [ht.1, hlen])
  have h₂ : 0 ≤ v := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [ht.1])
    (by linarith only [ht.2, hlen])
  have h₃ : 0 < d := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hlt) hlen
  have hs : d ≤ u+v := by
    have hx : d = u * Real.cos (t-l) + Real.cos (r-t) * v := by
      dsimp only [d,u,v]
      rw [← Real.sin_add]
      congr 1
      ring
    rw [hx]
    apply add_le_add
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one _) h₁
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.cos_le_one _) h₂
  have hcos : d*Real.cos t = u*Real.cos l + v*Real.cos r := by
    dsimp only [d,u,v]
    simp only [Real.sin_sub]
    ring
  have hsin : d*Real.sin t = u*Real.sin l + v*Real.sin r := by
    dsimp only [d,u,v]
    simp only [Real.sin_sub]
    ring
  apply (mul_le_mul_left h₃).mp
  calc
    d*m ≤ (u+v)*m := mul_le_mul_of_nonneg_right hs hm
    _ = u*m+v*m := by ring
    _ ≤ u*(A*Real.cos l+B*Real.sin l)+v*(A*Real.cos r+B*Real.sin r) :=
      add_le_add (mul_le_mul_of_nonneg_left hl h₁) (mul_le_mul_of_nonneg_left hr h₂)
    _ = d*(A*Real.cos t+B*Real.sin t) := by linear_combination -A*hcos-B*hsin

theorem cis_pi : cis Real.pi = -1 := by
  apply Complex.ext <;> simp

theorem cis_sub_pi (x : ℝ) : cis (x-Real.pi) = -cis x := by
  apply Complex.ext <;> simp [Real.cos_sub_pi, Real.sin_sub_pi]

theorem cis_add_pi (x : ℝ) : cis (x+Real.pi) = -cis x := by rw [cis_add, cis_pi]; ring

theorem cis_periodic : Function.Periodic cis (2*Real.pi) := by
  intro t
  convert (show cis (t+Real.pi+Real.pi) = cis t by simp only [cis_add_pi, neg_neg]) using 2
  ring

theorem dot_cis (t : ℝ) (w : ℂ) : dot (cis t) w = w.re*Real.cos t + w.im*Real.sin t := by
  simp only [dot, cis_re, cis_im]
  ring

theorem dot_cis_shift (t k : ℝ) (w : ℂ) :
    dot (cis (t+k)) w = dot (cis k) w * Real.cos t + dot (cis k * Complex.I) w * Real.sin t := by
  simp only [dot_cis, Real.cos_add, Real.sin_add, dot, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, sub_zero, zero_sub, cis_re, cis_im]
  ring

end Bellman.SO2
