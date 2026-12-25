import Bellman.SO2.Polygonal
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Summation by parts with several sources at the same visit

A source has a force and a vertex index. The estimate only depends on the
prefix sums, so several forest contacts can share a vertex and forces can
be subdivided into finitely many angle cells.
-/

namespace Bellman.SO2

private theorem dot_sum_left {ι : Type*} (w : ℂ) (s : Finset ι) (v : ι → ℂ) :
    dot (∑ i ∈ s, v i) w = ∑ i ∈ s, dot (v i) w := by
  rw [dot_comm, dot_sum_right]
  apply Finset.sum_congr rfl
  intro i _
  exact dot_comm w (v i)

private theorem sum_from_visit (x : ℕ → ℂ) (v : ℂ) {i n : ℕ} (hi : i ≤ n) :
    (∑ j ∈ Finset.range n, if i ≤ j then dot v (x j - x (j+1)) else 0) =
      dot v (x i - x n) := by
  have he : (Finset.range n).filter (fun j => i ≤ j) = Finset.Ico i n := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
  rw [← Finset.sum_filter, he, Finset.sum_Ico_eq_sub _ hi]
  simp_rw [dot_sub]
  rw [Finset.sum_range_sub', Finset.sum_range_sub']
  ring

/-- Balanced chronological forces give a real lower bound on polygonal length. -/
theorem finite_sources_work_le {ι : Type*} [Fintype ι]
    (x : ℕ → ℂ) (visit : ι → ℕ) (v : ι → ℂ) (n : ℕ) (K : ℝ)
    (hvisit : ∀ i, visit i ≤ n)
    (hbal : ∑ i, v i = 0)
    (hprefix : ∀ j < n, ‖∑ i ∈ Finset.univ.filter (fun i => visit i ≤ j), v i‖ ≤ K) :
    (∑ i, dot (v i) (x (visit i))) ≤ K * ∑ j ∈ Finset.range n, ‖x (j+1)-x j‖ := by
  classical
  calc
    _ = ∑ i, dot (v i) (x (visit i) - x n) := by
      simp_rw [dot_sub]
      rw [Finset.sum_sub_distrib, ← dot_sum_left, hbal, dot_comm, dot_zero, sub_zero]
    _ = ∑ i, ∑ j ∈ Finset.range n, if visit i ≤ j then dot (v i) (x j-x (j+1)) else 0 :=
      Finset.sum_congr rfl fun i _ => (sum_from_visit x (v i) (hvisit i)).symm
    _ = ∑ j ∈ Finset.range n,
        dot (∑ i ∈ Finset.univ.filter (fun i => visit i ≤ j), v i) (x j - x (j+1)) := by
      rw [Finset.sum_comm]
      simp_rw [dot_sum_left, Finset.sum_filter]
    _ ≤ ∑ j ∈ Finset.range n, K*‖x (j+1)-x j‖ := by
      apply Finset.sum_le_sum
      intro j hj
      have h := hprefix j (Finset.mem_range.mp hj)
      have he := dot_le (∑ i ∈ Finset.univ.filter (fun i => visit i ≤ j), v i) (x j-x (j+1))
      rw [norm_sub_rev] at he
      exact he.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    _ = _ := by rw [Finset.mul_sum]

end Bellman.SO2
