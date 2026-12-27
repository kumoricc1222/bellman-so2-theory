import Bellman.RightPilot.Arc23.Eliminants

open Set Real
namespace Bellman.RightPilot.Arc23.Events
noncomputable section

/-- Track both weak inequalities so that double squaring loses neither
the zero nor the side of the transition. -/
def SameSign (x y : ℝ) : Prop := (x ≤ 0 ↔ y ≤ 0) ∧ (0 ≤ x ↔ 0 ≤ y)

theorem SameSign.trans {x y z : ℝ} (h : SameSign x y) (h' : SameSign y z) :
    SameSign x z := ⟨h.1.trans h'.1,h.2.trans h'.2⟩

theorem SameSign.eq_zero {x y : ℝ} (h : SameSign x y) : x = 0 ↔ y = 0 :=
  ⟨fun he => le_antisymm (h.1.mp he.le) (h.2.mp he.ge),
    fun he => le_antisymm (h.1.mpr he.le) (h.2.mpr he.ge)⟩

theorem same_of_mul {x y c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : c*x = d*y) :
    SameSign x y := by
  constructor
  · constructor
    · intro hx
      apply le_of_not_gt
      intro hy
      exact not_le.mpr (mul_pos hd hy) (h ▸ mul_nonpos_of_nonneg_of_nonpos hc.le hx)
    · intro hy
      apply le_of_not_gt
      intro hx
      exact not_le.mpr (mul_pos hc hx) (h.symm ▸ mul_nonpos_of_nonneg_of_nonpos hd.le hy)
  · constructor
    · intro hx
      apply le_of_not_gt
      intro hy
      exact not_le.mpr (mul_neg_of_pos_of_neg hd hy) (h ▸ mul_nonneg hc.le hx)
    · intro hy
      apply le_of_not_gt
      intro hx
      exact not_le.mpr (mul_neg_of_pos_of_neg hc hx) (h.symm ▸ mul_nonneg hd.le hy)

def gap (z k : ℝ) := (1-z)*(D2 z - U z^2) - z*(U z-k)^2

private theorem rationalize {z k f h p q : ℝ} (hz : Bounds z)
    (hf : f < 0) (hh : 0 < h) (hq : 0 < q)
    (mid : gap z k = 4*z*(1-z)^2*(f+h*√(E2 z)))
    (fin : h^2*E2 z - f^2 = q*p) : SameSign (gap z k) p := by
  have h0 : 0 < 1-z := by linarith only [hz.hi]
  have hz0 := hz.pos
  have he := hz.e
  have c : 0 < h*√(E2 z) - f := sub_pos.mpr (hf.trans (by positivity))
  apply same_of_mul c (show 0 < 4*z*(1-z)^2*q by positivity)
  rw [mid,mul_assoc (4*z*(1-z)^2) q p,← fin]
  linear_combination 4*z*(1-z)^2*h^2 * Real.sq_sqrt he.le

set_option maxHeartbeats 1200000 in
theorem upper_gap {z : ℝ} (hz : z ∈ slab) : SameSign (gap z (B z)) (upper z) := by
  have h := bounds hz
  refine rationalize h h.f h.h
    (mul_pos (show 0 < 1-2*z by linarith only [h.hi])
      (show 0 < 1-4*z by linarith only [h.hi])) ?_ ?_
  · unfold gap U T B D2 F H
    have he := Real.sq_sqrt h.e.le
    unfold E2 at he ⊢
    linear_combination -(1-z)^2 * he
  · unfold H F upper E2
    ring

set_option maxHeartbeats 1200000 in
theorem lower_gap {z : ℝ} (hz : z ∈ slab) : SameSign (gap z (K z)) (lower z) := by
  have h := bounds hz
  refine rationalize h h.fn h.hn
    (mul_pos (mul_pos (show (0:ℝ) < 4 by norm_num) h.aux_pos) h.d) ?_ ?_
  · unfold gap U T K B W D2 FN HN
    have he := Real.sq_sqrt h.e.le
    unfold E2 at he ⊢
    linear_combination -(1-z)^2 * he
  · unfold HN FN lower E2 aux D2
    ring

end
end Bellman.RightPilot.Arc23.Events
