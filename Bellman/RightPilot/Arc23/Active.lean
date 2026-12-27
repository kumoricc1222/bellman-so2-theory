import Bellman.RightPilot.Arc23.Bridge

open Set Real Bellman.SO2
namespace Bellman.RightPilot.Arc23.Events
open Reflection
noncomputable section

namespace Frame
variable {z a b : ℝ} (h : Frame z a b)
include h

/-- A unit S24 end tangent with its vertical balance identifies the algebraic
root. The argument uses no ordering relative to the as yet unknown root. -/
theorem root_of_angle {s : ℝ} (hc : cs a b = cos s)
    (hs : a*sin s = b*(cos s - (ur a b).re)) : z = right := by
  have hg : gap z (B z) = 0 := by
    unfold gap
    rw [← h.norm_sq, ← h.d_cs, ← h.real_part, hc, ← h.a2]
    have ht : 1-cos s ^ 2 = sin s ^ 2 := by linarith only [sin_sq_add_cos_sq s]
    calc
      _ = d a b ^ 2 * (a^2*(1-cos s^2)-b^2*(cos s-(ur a b).re)^2) := by
        rw [h.b2]
        ring
      _ = 0 := by rw [ht,← mul_pow,← mul_pow,hs,sub_self,mul_zero]
  exact (upper_zero (bounds h.mem).hi.le).mp ((upper_gap h.mem).eq_zero.mp hg)

theorem mu_zero (hr : z ≤ right) : mu a b = 0 ↔ z = right :=
  (h.mu_sign hr).eq_zero.trans (upper_zero (bounds h.mem).hi.le)

theorem dn_zero (hr : z ≤ right) : dn a b = 0 ↔ z = left :=
  (h.dn_sign hr).eq_zero.trans (lower_zero (bounds h.mem).hi.le)

theorem signs (hr : z ≤ right) :
    dn a b ≤ 0 ∧ 0 ≤ mu a b ↔ z ∈ Icc left right :=
  (and_congr (h.dn_sign hr).1 (h.mu_sign hr).2).trans (active_iff (bounds h.mem).hi.le)

theorem factor : ‖n0 a b‖^2 - 1 = mu a b * dn a b := by
  rw [← dot_self]
  exact n0_factor h.unit (n0_eq h.unit h.ha.ne' h.hb.ne' h.ray)
    (force_units h.unit h.ray).2.2.2

theorem disk (hl : left ≤ z) (hr : z ≤ right) : ‖n0 a b‖ ≤ 1 := by
  obtain ⟨hd,hm⟩ := (h.signs hr).mpr ⟨hl,hr⟩
  nlinarith only [h.factor,mul_nonpos_of_nonneg_of_nonpos hm hd]

theorem unit_iff (hl : left ≤ z) (hr : z ≤ right) :
    ‖n0 a b‖ = 1 ↔ z = left ∨ z = right := by
  have he : ‖n0 a b‖ = 1 ↔ ‖n0 a b‖^2 - 1 = 0 := by
    constructor
    · intro hh; rw [hh]; norm_num
    · intro hh; nlinarith only [hh,norm_nonneg (n0 a b)]
  rw [he,h.factor,mul_eq_zero,h.mu_zero hr,h.dn_zero hr,or_comm]

theorem exterior (hl : z < left) : 1 < ‖n0 a b‖ := by
  have hr := hl.trans left_lt_right
  have hz : z ∈ Iic (1/4 : ℝ) := (bounds h.mem).hi.le
  have hm : 0 < mu a b := lt_of_not_ge (fun he => by
    linarith only [(h.mu_sign hr.le).1.mp he,upper_decreases hz right_mem hr,right_spec.2])
  have hd : 0 < dn a b := lt_of_not_ge (fun he => by
    linarith only [(h.dn_sign hr.le).1.mp he,lower_decreases hz left_mem hl,left_spec.2])
  nlinarith only [h.factor,mul_pos hm hd,norm_nonneg (n0 a b)]

theorem quadrant (hr : z ≤ right) : 0 < cs a b ∧ 0 < ss a b := by
  have hc := (bounds h.mem).b.trans (bounds h.mem).cone
  exact ⟨pos_of_mul_pos_right (hc.trans_eq h.d_cs.symm) h.positive.le,
    sqrt_pos.mpr (h.short hr)⟩

theorem nu_pos : 0 < nu a b := by
  have hn := d_nu h.unit h.hb.ne' h.ray
  apply pos_of_mul_pos_right _ h.positive.le
  rw [hn]
  exact mul_pos h.ha (by linarith only [h.b2,(bounds h.mem).hi])

theorem lambda_pos : 0 < lam a b := by
  apply pos_of_mul_pos_right _ h.positive.le
  rw [d_lam h.unit h.hb.ne' h.ray,show b^4 = z^2 by rw [← h.b2]; ring,h.b2]
  have hz : 1/5 ≤ z := by linarith only [h.mem.1]
  have hq := (bounds h.mem).hi
  nlinarith only [hz,hq,mul_le_mul_of_nonneg_right hq.le (bounds h.mem).pos.le]

end Frame

/-- For the explicit three-atom forces, the unsplit prefix stays in the
unit disk precisely between the two contacts on this extension. -/
theorem disk_iff {z : ℝ} (hz : z ∈ slab) (hr : z ≤ right) :
    ‖n0 (legA z) (legB z)‖ ≤ 1 ↔ left ≤ z :=
  ⟨fun he => le_of_not_gt (fun hl => not_le.mpr ((for_legs hz).exterior hl) he),
    fun hl => (for_legs hz).disk hl hr⟩

end
end Bellman.RightPilot.Arc23.Events
