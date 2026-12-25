import Bellman.Triangle.OptimalLimit
import Bellman.Triangle.ArcWork

open Set Bellman.SO2 Bellman.General
namespace Bellman.Analysis

/-- The epsilon-delta definition of absolute continuity, in the stronger
version allowing overlap among the finite family of intervals. -/
theorem arc_absolute_continuity (P : ℝ → ℂ) (h : LipschitzWith 1 P)
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ (n : ℕ) (a b : ℕ → ℝ),
      (∑ i ∈ Finset.range n, |b i - a i|) < δ →
      (∑ i ∈ Finset.range n, ‖P (b i) - P (a i)‖) < ε := by
  refine ⟨ε,he,?_⟩
  intro n a b bound
  apply lt_of_le_of_lt _ bound
  apply Finset.sum_le_sum
  intro i _
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm] using h.dist_le_mul (b i) (a i)

end Bellman.Analysis
