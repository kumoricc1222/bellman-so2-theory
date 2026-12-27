import Bellman.RightPilot.Arc24.Joined
import Bellman.RightPilot.Arc24.Left.Original
import Bellman.RightPilot.Arc24.Original

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Joined
open Arc25 Continue25.Contact

noncomputable section

private theorem split {z : ℝ} (hz : z ∈ interval) :
    z ∈ Left.interval ∨ z ∈ Band.interval := by
  by_cases h : z ≤ 21/100
  · exact Or.inl ⟨hz.1,h⟩
  · exact Or.inr ⟨le_of_lt (lt_of_not_ge h),hz.2⟩

theorem ranges {z : ℝ} (hz : z ∈ interval) :
    z ∈ Ioo (0:ℝ) (1/2) ∧ selected z 1 ∈ Icc (0:ℝ) 1 := by
  rcases split hz with hl|hr
  · simpa only [of_left hl] using Left.ranges hl
  · simpa only [of_right hr] using Band.ranges hr

def denominator (z : ℝ) := Length.den z (selected z 0) (selected z 1)

theorem den_pos {z : ℝ} (hz : z ∈ interval) : 0 < denominator z := by
  rcases split hz with hl|hr
  · simpa only [denominator, of_left hl, Left.denominator] using Left.den_pos hl
  · simpa only [denominator, of_right hr, Band.denominator] using Band.den_pos hr

theorem unit_directions {z : ℝ} (hz : z ∈ interval) :
    ‖Frame.U (selected z 0)‖ = 1 ∧
    ‖Frame.W z (selected z 0) (selected z 1)‖ = 1 ∧
    ‖Frame.V z (selected z 0) (selected z 1)‖ = 1 := by
  rcases split hz with hl|hr
  · rw [of_left hl]
    obtain ⟨hz',hr'⟩ := Left.ranges hl
    exact ⟨Frame.unit_U _, (Frame.force_iff_unit hz' hr').mp
      ⟨(Left.forces hl).1, (Left.forces hl).2.1⟩⟩
  · simpa only [of_right hr] using Band.unit_directions hr

/-- Original signed contact equations in the joined selected frame. -/
def original (z : ℝ) (y : (ℝ × ℝ × ℝ) × ℝ) : Prop :=
  contacts z (selected z 0) (selected z 1) y.1 y.2

theorem original_unique {z : ℝ} (hz : z ∈ interval) : ∃! y, original z y := by
  rcases split hz with hl|hr
  · simpa only [original, of_left hl, Left.original] using Left.original_unique hl
  · simpa only [original, of_right hr, Band.original] using Band.original_unique hr

theorem original_sign {z : ℝ} (hz : z ∈ interval) {v h ℓ d : ℝ}
    (hc : original z ((v,h,ℓ),d)) :
    (0 < h ↔ z < threshold) ∧ (h = 0 ↔ z = threshold) ∧ (h < 0 ↔ threshold < z) := by
  rcases split hz with hl|hr
  · have hc' : Left.original z ((v,h,ℓ),d) := by
      simpa only [original, of_left hl, Left.original] using hc
    have hp := Left.original_h_pos hl hc'
    have ht : z < threshold := lt_of_le_of_lt
      (hl.2.trans (by norm_num : (21/100:ℝ) ≤ 213/1000)) threshold_spec.1.1
    exact ⟨iff_of_true hp ht, iff_of_false hp.ne' ht.ne,
      iff_of_false (not_lt_of_ge hp.le) (not_lt_of_ge ht.le)⟩
  · have hc' : Band.original z ((v,h,ℓ),d) := by
      simpa only [original, of_right hr, Band.original] using hc
    exact Band.original_sign hr hc'

end
end Bellman.RightPilot.Arc24.Joined
