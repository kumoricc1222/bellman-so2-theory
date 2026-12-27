import Bellman.RightPilot.Arc23.Active
import Bellman.RightPilot.Arc23.EndGeometry

open Set Real Bellman.SO2
namespace Bellman.RightPilot.Arc23.Events.Frame
open Reflection
noncomputable section

variable {z a b : ℝ} (h : Frame z a b)
include h

theorem larger : (ur a b).re < cs a b := by
  apply lt_of_mul_lt_mul_left _ h.positive.le
  rw [h.real_part,h.d_cs]
  exact (bounds h.mem).cone

theorem projection : 97/100 < (ur a b).re := by
  obtain ⟨lo, hi⟩ := h.mem
  have hx : (1709/10000:ℝ) ≤ 1-4*z := by linarith only [hi]
  have hy : 1-4*z ≤ (1712/10000:ℝ) := by linarith only [lo]
  have h0 : (0:ℝ) ≤ 1709/10000 := by norm_num
  have m2 := pow_le_pow_left₀ h0 hx 2
  have m3 := pow_le_pow_left₀ h0 hx 3
  have M2 := pow_le_pow_left₀ (h0.trans hx) hy 2
  have M3 := pow_le_pow_left₀ (h0.trans hx) hy 3
  ring_nf at m2 m3 M2 M3
  have hb : 473/1000 < B z := by
    unfold B
    ring_nf
    linarith only [hy,m2,m3]
  have hd : D2 z < (481/1000)^2 := by
    unfold D2
    ring_nf
    linarith only [hx,M2,M3]
  have hd' : d a b < 481/1000 := by nlinarith only [hd,h.norm_sq]
  apply lt_of_mul_lt_mul_left _ h.positive.le
  rw [h.real_part]
  linarith only [hb,hd']

theorem small_sine (hr : z ≤ right) : ss a b < 1/4 := by
  have hs : ss a b^2 = 1-cs a b^2 := sq_sqrt (h.short hr).le
  nlinarith only [h.projection.trans h.larger,hs]

theorem shallow : b < a := by
  nlinarith only [h.ha,h.a2,h.b2,(bounds h.mem).hi]

theorem vertical (hr : z ≤ right) : mu a b * a - 2*ss a b < 0 := by
  have h0 := mul_neg_of_pos_of_neg (div_pos h.hb h.ha) (sub_neg.mpr h.larger)
  rw [mu,div_mul_cancel₀ _ h.ha.ne']
  linarith only [h0,(h.quadrant hr).2]

theorem kappa_pos (hr : z ≤ right) : 0 < kappa a b := by
  have hb : b/a < 3/4 := by
    apply (div_lt_iff₀ h.ha).mpr
    nlinarith only [h.a2,h.b2,(bounds h.mem).hi,h.ha,h.hb]
  have hy : -1 ≤ (ur a b).im := by
    have hn := (Reflection.unit_iff _).mp (ur_unit h.ray)
    linarith only [hn,neg_le_abs (ur a b).im,Complex.abs_im_le_norm (ur a b)]
  have hq := mul_le_mul_of_nonneg_left (show -1 ≤ (ur a b).im + ss a b by
    linarith only [hy,(h.quadrant hr).2]) (div_pos h.hb h.ha).le
  unfold kappa
  linarith only [h.projection.trans h.larger,hq,hb]

theorem first_positive (hr : z ≤ right) :
    a*ss a b/(1+cs a b) < b := by
  have hc := (h.quadrant hr).1
  have hb : a/4 < b := by nlinarith only [h.ha,h.hb,h.a2,h.b2,h.mem.1]
  apply (div_lt_iff₀ (show 0 < 1 + cs a b by positivity)).mpr
  linarith only [mul_lt_mul_of_pos_left (h.small_sine hr) h.ha,hb,mul_pos h.hb hc]

theorem entry (hr : z ≤ right) :
    0 < EndGeometry.v₁ a b (eta b (nu a b)) (nu a b) (cs a b) (ss a b) :=
  (EndGeometry.v₁_pos_iff (sqrt_pos.mpr h.eta_pos)).mpr (h.first_positive hr)

end
end Bellman.RightPilot.Arc23.Events.Frame
