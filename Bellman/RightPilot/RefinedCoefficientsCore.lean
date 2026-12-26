import Bellman.RightPilot.RefinedCoefficients

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Refined

/-- The remaining core coefficient in the lower-slab calibration is nonnegative. -/
theorem core_nonneg {z : ℝ} (hz : z ∈ Icc (238/1000 : ℝ) (6/25)) :
    0 ≤ 2 * (legB z * yRoot z / A0 z (yRoot z)) + lam2 z (yRoot z) := by
  have hz0 : 0 < z := by linarith [hz.1]
  have hz1 : z ≤ 1 := by linarith [hz.2]
  have hy := yRoot_mem_slab (show (1/5 : ℝ) ≤ z by linarith [hz.1])
    (show z ≤ (1/4 : ℝ) by linarith [hz.2])
  have hc := bounds hz
  have hl : -(2762/100000 : ℝ) ≤ lam2 z (yRoot z) := by
    linarith [hc.1.1, hc.2.2.2.1]
  have hb : (1/4 : ℝ) ≤ legB z := by
    unfold legB
    apply (Real.le_sqrt (by norm_num) hz0.le).2
    linarith [hz.1]
  have ha : (1/2 : ℝ) ≤ legA z := by
    unfold legA
    apply (Real.le_sqrt (by norm_num) (by linarith [hz.2])).2
    linarith [hz.2]
  have ha' : legA z ≤ 1 := by
    unfold legA
    apply (Real.sqrt_le_iff).2
    constructor <;> linarith
  have hy2 : (yRoot z)^2 ≤ (3/8 : ℝ)^2 := by
    nlinarith [hy.1, hy.2]
  have hz2 : z * (yRoot z)^2 ≤ (1/4 : ℝ)*(3/8)^2 :=
    mul_le_mul (show z ≤ (1/4 : ℝ) by linarith [hz.2]) hy2
      (sq_nonneg _) (by norm_num)
  have hA : A0 z (yRoot z) ≤ 1 := by
    unfold A0
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · unfold d
      nlinarith [hz2]
  have hAp := A0_pos hz0 hz1 (yRoot z)
  have hby : (1/16 : ℝ) ≤ legB z * yRoot z := by
    have hh := mul_le_mul hb hy.1 (by norm_num : (0 : ℝ) ≤ 1/4)
      (show 0 ≤ legB z by linarith)
    nlinarith only [hh]
  have hdiv : (1/16 : ℝ) ≤ legB z * yRoot z / A0 z (yRoot z) := by
    apply (le_div_iff₀ hAp).2
    linarith
  linarith

end Bellman.RightPilot.Refined
