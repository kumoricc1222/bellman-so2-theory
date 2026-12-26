import Bellman.SO2.S27.Support
import Bellman.SO2.S27.GateBounds

namespace Bellman.SO2.S27
open Set
open scoped ENNReal

/-- The two arc windows collapse at 30 degrees. This is the exact length
of the resulting escaping five-segment candidate. -/
theorem candidate_length_at_left (z : Icc (1/4 : ℝ) S28.e27) (hz : (z : ℝ) = 1/4) :
    length (candidate z) = ENNReal.ofReal ((3*Real.sqrt 2-Real.sqrt 6)/2) := by
  obtain ⟨hl,hq⟩ := branch_angles_at_left z hz
  have hA : legA z = Real.sqrt 3/2 := by
    rw [legA,hz,show (1:ℝ)-1/4=3/4 by norm_num,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3)]
    rw [show Real.sqrt 4 = 2 by rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hB : legB z = 1/2 := by
    rw [legB,hz,show (1/4:ℝ)=(1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have ht : Real.arcsin (legB z) = Real.pi/6 := by
    rw [hB,← Real.sin_pi_div_six,Real.arcsin_sin] <;> linarith only [Real.pi_pos]
  have hs2 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]; norm_num
  have hs6 : Real.sqrt 3 * Real.sqrt 6 = 3*Real.sqrt 2 := by
    rw [← hs2,← mul_assoc,← pow_two,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hs : Real.sin (Real.pi/12) = (Real.sqrt 6-Real.sqrt 2)/4 := by
    rw [show Real.pi/12=Real.pi/4-Real.pi/6 by ring,Real.sin_sub,
      Real.sin_pi_div_four,Real.cos_pi_div_six,Real.cos_pi_div_four,Real.sin_pi_div_six]
    linear_combination hs2 / 4
  have hc : Real.cos (Real.pi/12) = (Real.sqrt 6+Real.sqrt 2)/4 := by
    rw [show Real.pi/12=Real.pi/4-Real.pi/6 by ring,Real.cos_sub,
      Real.sin_pi_div_four,Real.cos_pi_div_six,Real.cos_pi_div_four,Real.sin_pi_div_six]
    linear_combination hs2 / 4
  rw [length_candidate,length_eq_radius_mul_mass]
  congr 1
  unfold candidateMass entryAngle delta S28.radius
  rw [hl,hq,ht]
  dsimp only
  rw [show -(Real.pi/6)-(-Real.pi/4)=Real.pi/12 by ring,
    show -Real.pi/4 = -(Real.pi/4) by ring,show -Real.pi/12 = -(Real.pi/12) by ring,
    Real.cos_neg,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_four,hs,hc,hA,hB]
  calc
    _ = Real.sqrt 2/4 - (Real.sqrt 6+Real.sqrt 2)/16 +
        7*Real.sqrt 3*(Real.sqrt 6-Real.sqrt 2)/16 := by
      field_simp [show Real.sqrt 3 ≠ 0 by positivity]
      ring
    _ = _ := by linear_combination (7/16)*hs6-(7/16)*hs2

end Bellman.SO2.S27
