import Bellman.RightPilot.Arc24.Joined
import Mathlib.Data.Real.Pi.Bounds

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24
open Arc25

/-- The short arc has two distinct endpoints when its initial angle is positive. -/
theorem strict_arc {z r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Ioc (0:ℝ) 1) :
    0 < endAngle z r ∧ endAngle z r < r := by
  have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
  obtain ⟨hc,hs,he⟩ := endAngle_spec hz hr'
  have ha := legA_pos (show z < 1 by linarith only [hz.2])
  have hb := legB_pos hz.1
  have ha2 := legA_sq (show z ≤ 1 by linarith only [hz.2])
  have hrpi : r < Real.pi := by linarith only [hr.2, Real.pi_gt_three]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hr.1 hrpi
  have hh2 : (height z r)^2 = 1-z*(Real.cos r)^2 := by
    unfold height
    apply Real.sq_sqrt
    have := mul_le_mul_of_nonneg_left (Real.cos_sq_le_one r) hz.1.le
    linarith only [this,hz.2]
  have hsquares : (height z r)^2 - (legA z * Real.cos r)^2 = (Real.sin r)^2 := by
    linear_combination hh2 - (Real.cos r)^2 * ha2 - Real.sin_sq_add_cos_sq r
  have hh : 0 ≤ height z r := Real.sqrt_nonneg _
  have hdiff : 0 < height z r - legA z * Real.cos r := by
    have hp := sq_pos_of_pos hsin
    by_contra! h
    have hm : 0 ≤ legA z * Real.cos r := by
      apply mul_nonneg ha.le
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hr.1,Real.pi_pos],
        by linarith only [hr.2,Real.pi_gt_three]⟩
    nlinarith only [hsquares,hp,hh,hm,h]
  have hspos : 0 < Real.sin (endAngle z r) := by
    rw [hs]
    unfold sinEnd
    nlinarith only [mul_pos hb hdiff]
  have hcos : Real.cos r < Real.cos (endAngle z r) := by
    rw [hc]
    unfold cosEnd
    have hp := mul_pos ha hdiff
    have heq : legA z * (height z r - legA z * Real.cos r) =
        legA z * height z r + z * Real.cos r - Real.cos r := by
      linear_combination -(Real.cos r) * ha2
    linarith only [hp,heq]
  have hpos : 0 < endAngle z r := by
    rcases he.1.eq_or_lt with h|h
    · rw [← h, Real.sin_zero] at hspos
      exact (lt_irrefl _ hspos).elim
    · exact h
  refine ⟨hpos, lt_of_le_of_ne he.2 ?_⟩
  intro h
  rw [h] at hcos
  exact lt_irrefl _ hcos

namespace Joined

theorem arc_order {z : ℝ} (hz : z ∈ interval) :
    0 < endAngle z (selected z 1) ∧ endAngle z (selected z 1) < selected z 1 := by
  have hz' : z ∈ Ioo (0:ℝ) (1/2) :=
    ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hr : selected z 1 ∈ Ioc (0:ℝ) 1 := by
    by_cases h : z ≤ 21/100
    · have hl : z ∈ Left.interval := ⟨hz.1,h⟩
      rw [of_left hl]
      have ht := GridInterval.contains_iff.mp ((Arc25.Cell.domain_iff.mp (Left.spec hl).1) 1)
      norm_num [Left.cell, Arc25.Cell.sides, GridInterval.scale] at ht
      exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    · have hb : z ∈ Band.interval := ⟨le_of_lt (lt_of_not_ge h),hz.2⟩
      rw [of_right hb]
      have ht := GridInterval.contains_iff.mp ((Arc25.Cell.domain_iff.mp (Band.spec hb).1) 1)
      norm_num [Band.cell, Arc25.Cell.sides, GridInterval.scale] at ht
      exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  exact strict_arc hz' hr

end Joined
end Bellman.RightPilot.Arc24
