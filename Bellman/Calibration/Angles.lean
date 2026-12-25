import Bellman.SO2.Model
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators
namespace Bellman.Calibration

theorem binary_prefix_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, (2 : ℤ)^k) = 2^n-1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- The labels strictly between two gaps form one contiguous mask. -/
theorem binary_gap_mask {i j : ℕ} (h : i ≤ j) :
    (∑ k ∈ Finset.Ico i j, (2 : ℤ)^k) = 2^j-2^i := by
  rw [Finset.sum_Ico_eq_sub _ h, binary_prefix_sum, binary_prefix_sum]
  ring

/-- The uniform sagitta bound for an angular window of width h. -/
theorem sagitta_le (h : ℝ) : 1 - Real.cos (h/2) ≤ h^2/8 := by
  have hs := Real.sin_sq_le_sq (x := h/4)
  have hc := Real.cos_two_mul (h/4)
  have ht := Real.sin_sq_add_cos_sq (h/4)
  have he : 2 * (h/4) = h/2 := by ring
  rw [he] at hc
  nlinarith only [hs, hc, ht]

theorem radius_sagitta_le {r h : ℝ} (hr : 0 ≤ r) :
    r * (1 - Real.cos (h/2)) ≤ r*h^2/8 := by
  have := mul_le_mul_of_nonneg_left (sagitta_le h) hr
  linarith

end Bellman.Calibration

