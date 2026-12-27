import Bellman.RightPilot.Arc23.Gap

open Set Real
namespace Bellman.RightPilot.Arc23.Events
noncomputable section

/-- Recover the unsquared radical from the upper event inequality. -/
theorem radicand_pos {z : ℝ} (hz : z ∈ slab) (hr : z ≤ right) :
    0 < D2 z - U z^2 := by
  have h := bounds hz
  have hu : 0 ≤ upper z := right_spec.2.symm.trans_le
    (upper_decreases.antitoneOn h.hi.le right_mem hr)
  have hg : 0 ≤ gap z (B z) := (upper_gap hz).2.mpr hu
  have hp : 0 < z*(U z - B z)^2 := mul_pos h.pos (sq_pos_of_pos (sub_pos.mpr h.cone))
  exact pos_of_mul_pos_right (hp.trans_le (sub_nonneg.mp hg)) (by linarith only [h.hi])

def signal (z k : ℝ) := √(1-z)*√(D2 z-U z^2) - √z*(U z-k)

theorem signal_gap {z k : ℝ} (hz : z ∈ slab) (hr : z ≤ right) (hk : k ≤ B z) :
    SameSign (signal z k) (gap z k) := by
  have h := bounds hz
  have ha : 0 < 1-z := by linarith only [h.hi]
  have hb := h.pos
  have hs := radicand_pos hz hr
  have hU := sub_pos.mpr (hk.trans_lt h.cone)
  refine same_of_mul (show 0 < √(1-z)*√(D2 z-U z^2) + √z*(U z-k) by positivity)
    (show (0:ℝ) < 1 by norm_num) ?_
  unfold signal gap
  rw [← sq_sub_sq, mul_pow, mul_pow, sq_sqrt ha.le, sq_sqrt hb.le, sq_sqrt hs.le, one_mul]

theorem signal_upper {z : ℝ} (hz : z ∈ slab) (hr : z ≤ right) :
    SameSign (signal z (B z)) (upper z) :=
  (signal_gap hz hr le_rfl).trans (upper_gap hz)

theorem signal_lower {z : ℝ} (hz : z ∈ slab) (hr : z ≤ right) :
    SameSign (signal z (K z)) (lower z) := by
  have h := bounds hz
  have hk : K z ≤ B z := add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (by linarith only [h.hi]) h.w.le)
  exact (signal_gap hz hr hk).trans (lower_gap hz)

end
end Bellman.RightPilot.Arc23.Events
