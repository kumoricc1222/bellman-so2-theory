import Bellman.SO2.S26.Upper
import Bellman.SO2.S27.EndpointGlobal

/-!
# Exact SO(2) optimum and dual realizers at z = 1/4 (30 degrees)

Connects `S26.zPath (1 / 4)` to `S27.exact_at_left` to prove:
1. `optimum (1 / 4) = ENNReal.ofReal ((3 * Real.sqrt 2 - Real.sqrt 6) / 2)`
2. `S26.zPath (1 / 4)` is globally optimal at `z = 1 / 4`.
3. Both `S26.zPath (1 / 4)` and `S27.candidate` achieve `optimum (1 / 4)`.
-/

open scoped ENNReal

namespace Bellman.SO2.S26

private theorem quarter_mem_S27 : (1 / 4 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) S28.e27 :=
  ⟨le_rfl, by linarith only [S28.e27_spec.1.1]⟩

theorem optimum_le {z : ℝ} (hz0 : 1 / 5 ≤ z) (hz1 : z ≤ 1 / 4) :
    optimum z ≤ ENNReal.ofReal (totalLength z) := by
  obtain ⟨γ, he, hr, hl⟩ := upper_bound hz0 hz1
  exact sInf_le ⟨γ, he, hr, hl⟩

theorem exact_at_quarter :
    optimum (1 / 4) = ENNReal.ofReal ((3 * Real.sqrt 2 - Real.sqrt 6) / 2) := by
  let z27 : Set.Icc (1 / 4 : ℝ) S28.e27 := ⟨1 / 4, quarter_mem_S27⟩
  exact S27.exact_at_left z27 rfl

theorem zPath_is_optimal_at_quarter :
    EscapesAt (1 / 4) (zPath (1 / 4)) ∧ Rectifiable (zPath (1 / 4)) ∧
      length (zPath (1 / 4)) = optimum (1 / 4) := by
  have hz0 : (1 / 5 : ℝ) ≤ 1 / 4 := by norm_num
  have hz1 : (1 / 4 : ℝ) ≤ 1 / 4 := le_rfl
  have he := zPath_escapes hz0 hz1
  have hl := length_zPath (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 4)
  have hr : Rectifiable (zPath (1 / 4)) := by rw [Rectifiable, hl]; exact ENNReal.ofReal_ne_top
  refine ⟨he, hr, ?_⟩
  rw [hl, exact_at_quarter]
  unfold totalLength
  rw [length_at_quarter]

theorem dual_realizers_at_quarter :
    let z27 : Set.Icc (1 / 4 : ℝ) S28.e27 := ⟨1 / 4, quarter_mem_S27⟩
    (EscapesAt (1 / 4) (zPath (1 / 4)) ∧ Rectifiable (zPath (1 / 4)) ∧
      length (zPath (1 / 4)) = optimum (1 / 4)) ∧
    (EscapesAt (1 / 4) (S27.candidate z27) ∧ Rectifiable (S27.candidate z27) ∧
      length (S27.candidate z27) = optimum (1 / 4)) := by
  let z27 : Set.Icc (1 / 4 : ℝ) S28.e27 := ⟨1 / 4, quarter_mem_S27⟩
  refine ⟨zPath_is_optimal_at_quarter, ?_⟩
  have hopt := S27.candidate_optimal_at_left z27 rfl
  refine ⟨hopt.1, S27.candidate_rectifiable z27, ?_⟩
  rw [S27.candidate_length_at_left z27 rfl, exact_at_quarter]

end Bellman.SO2.S26
