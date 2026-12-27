import Bellman.RightPilot.Arc23.Signals
import Bellman.RightPilot.Arc23.Reflection

open Set Real Bellman.SO2
namespace Bellman.RightPilot.Arc23.Events
open Reflection
noncomputable section

structure Frame (z a b : ℝ) : Prop where
  mem : z ∈ slab
  ha : 0 < a
  hb : 0 < b
  a2 : a^2 = 1-z
  b2 : b^2 = z

theorem for_legs {z : ℝ} (hz : z ∈ slab) : Frame z (legA z) (legB z) := by
  have h := bounds hz
  have hi : z < 1 := by linarith only [h.hi]
  exact ⟨hz, legA_pos hi, legB_pos h.pos, legA_sq hi.le, legB_sq h.pos.le⟩

namespace Frame
variable {z a b : ℝ} (h : Frame z a b)
include h

theorem unit : a^2 + b^2 = 1 := by rw [h.a2,h.b2]; ring

theorem ray : 0 < aa a b ^ 2 + bb b ^ 2 :=
  ray_exists h.hb (by linarith only [h.b2,(bounds h.mem).hi])

theorem positive : 0 < d a b := sqrt_pos.mpr h.ray

theorem norm_sq : d a b ^ 2 = D2 z := by
  rw [d_sq h.unit]
  unfold D2
  rw [← h.b2]
  ring

theorem real_part : d a b * (ur a b).re = B z := by
  rw [d_ur_re h.ray]
  unfold B bb
  rw [← h.b2]
  ring

theorem eta_radicand : d a b ^ 2 * (1-b^2*nu a b^2) = E2 z := by
  calc
    _ = d a b ^ 2 - b^2*(d a b * nu a b)^2 := by ring
    _ = E2 z := by
      rw [h.norm_sq,d_nu h.unit h.hb.ne' h.ray,mul_pow,h.a2,h.b2]
      unfold D2 E2
      ring

theorem eta_pos : 0 < 1-b^2*nu a b^2 :=
  pos_of_mul_pos_right ((bounds h.mem).e.trans_eq h.eta_radicand.symm) (sq_nonneg _)

theorem d_eta : d a b * eta b (nu a b) = √(E2 z) := by
  unfold eta
  rw [← h.eta_radicand,sqrt_mul (sq_nonneg _),sqrt_sq h.positive.le]

theorem d_cs : d a b * cs a b = U z := by
  calc
    _ = a^2*(d a b*lam a b) - a*b*(d a b*(ur a b).im) + b^2*(d a b*(ur a b).re)
        - a^2*(d a b*eta b (nu a b)) + a^3*(d a b*nu a b) := by unfold cs; ring
    _ = U z := by
      rw [d_lam h.unit h.hb.ne' h.ray,d_ur_im h.ray,h.real_part,h.d_eta,
        d_nu h.unit h.hb.ne' h.ray]
      unfold U T B aa
      rw [show b^4 = z^2 by rw [← h.b2]; ring,h.b2]
      ring_nf
      simp only [show a^4 = (1-z)^2 by rw [← h.a2]; ring,h.a2,h.b2]
      ring

theorem end_radicand : d a b ^ 2 * (1-cs a b^2) = D2 z-U z^2 := by
  rw [← h.norm_sq,← h.d_cs]
  ring

theorem short (hr : z ≤ right) : 0 < 1-cs a b^2 :=
  pos_of_mul_pos_right ((radicand_pos h.mem hr).trans_eq h.end_radicand.symm) (sq_nonneg _)

theorem d_ss : d a b * ss a b = √(D2 z-U z^2) := by
  unfold ss
  rw [← h.end_radicand,sqrt_mul (sq_nonneg _),sqrt_sq h.positive.le]

theorem mu_scaled : (a^2*d a b)*mu a b = signal z (B z) := by
  have ha := h.ha.ne'
  unfold signal mu
  rw [show √(1-z) = a by rw [← h.a2,sqrt_sq h.ha.le],
    show √z = b by rw [← h.b2,sqrt_sq h.hb.le],← h.d_ss,← h.d_cs,← h.real_part]
  field_simp
  <;> ring

theorem dn_scaled : (a^2*d a b)*dn a b = signal z (K z) := by
  have hw : d a b * dot (w a b) (nt a b) = b * W z := by
    rw [d_dot_w_nt h.unit h.hb.ne' h.ray]
    unfold W
    rw [← h.b2]
    ring
  rw [dn,mul_add,h.mu_scaled]
  unfold signal K
  rw [show √z = b by rw [← h.b2,sqrt_sq h.hb.le],h.a2]
  linear_combination 2*(1-z)*hw

theorem mu_sign (hr : z ≤ right) : SameSign (mu a b) (upper z) :=
  (same_of_mul (mul_pos (sq_pos_of_pos h.ha) h.positive) zero_lt_one
    (h.mu_scaled.trans (one_mul _).symm)).trans (signal_upper h.mem hr)

theorem dn_sign (hr : z ≤ right) : SameSign (dn a b) (lower z) :=
  (same_of_mul (mul_pos (sq_pos_of_pos h.ha) h.positive) zero_lt_one
    (h.dn_scaled.trans (one_mul _).symm)).trans (signal_lower h.mem hr)

end Frame

end
end Bellman.RightPilot.Arc23.Events
