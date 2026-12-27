import Bellman.RightPilot.Arc24.Directions
import Bellman.RightPilot.Arc24.Joined
import Bellman.RightPilot.Arc25.Profile

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.NormalDisk
open Bellman.RightPilot.Arc25 Bellman.RightPilot.Arc24.Frame
noncomputable section

/-- The continuous prefix on the middle source window, before the jump at q. -/
def normal (z χ r δ : ℝ) : ℂ := U χ + turn (legB z / legA z) (u r - u δ)

theorem at_end (z χ r : ℝ) : normal z χ r r = U χ := by
  simp [normal, turn]

theorem unit_U (χ : ℝ) : ‖U χ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [U]
  nlinarith only [Real.sin_sq_add_cos_sq χ]

/-- A short window with unit terminal value is controlled by its other
endpoint. This result makes no assumption on the separate post-q force. -/
theorem normal_bound {z χ r s δ : ℝ} (hw : r-s < Real.pi)
    (hl : s ≤ δ) (hr : δ ≤ r) (hs : ‖normal z χ r s‖ ≤ 1) :
    ‖normal z χ r δ‖ ≤ 1 := by
  let t := legB z / legA z
  let A := U χ + turn t (u r)
  let B := (-(1+(t:ℂ)*Complex.I) : ℂ)
  have he (d : ℝ) : profile A B d = normal z χ r d := by
    unfold profile A B normal turn t
    ring
  rw [← he δ]
  apply profile_bound (l := s) (r := r) (δ := δ) ?_ hw hl hr
  · rwa [he]
  · rw [he, at_end, unit_U]
  · dsimp only [B]
    nlinarith only [q_profile_constant t, sq_nonneg ‖A‖]

private theorem normal_sq {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    ‖normal z χ r (endAngle z r)‖^2 - 1 = Equations.force z χ r 0 := by
  obtain ⟨hc,hs,_⟩ := endAngle_spec hz hr
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [normal, turn, U, u, cis_re, cis_im, Real.cos_neg, Real.sin_neg,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,hc,hs,Equations.force, Matrix.cons_val_zero,
    cosEnd,sinEnd,height,legA,legB,div_eq_mul_inv]
  simp only [pow_two, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  simp only [mul_assoc, Real.mul_self_sqrt hz.1.le]
  ring_nf

theorem selected_angle {z : ℝ} (hz : z ∈ Joined.interval) :
    Joined.selected z 1 ∈ Icc (0:ℝ) 1 := by
  by_cases h : z ≤ 21/100
  · have hl : z ∈ Left.interval := ⟨hz.1,h⟩
    rw [Joined.of_left hl]
    have hh := (Cell.domain_iff.mp (Left.spec hl).1) 1
    change (Left.cell.Q).Contains (Left.selected z 1) at hh
    have hh' := GridInterval.contains_iff.mp hh
    norm_num [Left.cell, GridInterval.scale] at hh'
    constructor <;> linarith only [hh'.1,hh'.2]
  · have hb : z ∈ Band.interval := ⟨le_of_lt (lt_of_not_ge h),hz.2⟩
    rw [Joined.of_right hb]
    have hh := (Band.domain.mp (Band.spec hb).1).2.1
    constructor <;> linarith only [hh.1,hh.2]

/-- The whole Q_N window on the joined branch, including both endpoints. -/
theorem joined_bound {z δ : ℝ} (hz : z ∈ Joined.interval)
    (hd : δ ∈ Icc (endAngle z (Joined.selected z 1)) (Joined.selected z 1)) :
    ‖normal z (Joined.selected z 0) (Joined.selected z 1) δ‖ ≤ 1 := by
  have hz' : z ∈ Ioo (0:ℝ) (1/2) := by
    constructor <;> dsimp [Joined.interval] at hz <;> linarith only [hz.1,hz.2]
  have hr := selected_angle hz
  have he := (endAngle_spec hz' hr).2.2
  have hh := normal_sq (χ := Joined.selected z 0) hz' hr
  rw [(Joined.forces hz).1] at hh
  have hs : ‖normal z (Joined.selected z 0) (Joined.selected z 1)
      (endAngle z (Joined.selected z 1))‖ ≤ 1 := by
    nlinarith only [hh, norm_nonneg (normal z (Joined.selected z 0) (Joined.selected z 1)
      (endAngle z (Joined.selected z 1)))]
  exact normal_bound (by linarith only [hr.2,he.1,Real.pi_gt_three]) hd.1 hd.2 hs

end
end Bellman.RightPilot.Arc24.NormalDisk


