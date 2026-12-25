import Bellman.Calibration.Assignment
import Bellman.Calibration.Cuts
import Bellman.Calibration.Angles
import Bellman.Calibration.Contacts
import Bellman.Calibration.ArcIntegral
import Bellman.Calibration.Approximation
import Bellman.Calibration.TailIntegrability
import Bellman.Calibration.EqualityMeasure
import Bellman.Calibration.Velocity

open scoped BigOperators
namespace Bellman.Calibration
open Bellman.SO2

/-- Finite directional sources, with one common mass per direction. -/
theorem finite_direction_bound {ι : Type*} [Fintype ι]
    (x : ℕ → ℂ) (n : ℕ) (q : ι → ℂ) (w : Fin 3 → ℂ)
    (mass : ι → ℝ) (visit : ι → Fin 3 → ℕ) (s : ι → Fin 3 → ℝ)
    (hw : ∑ j, w j = 0) (hm : ∀ i, 0 ≤ mass i)
    (hv : ∀ i j, visit i j ≤ n)
    (hs : ∀ i j, dot (q i * w j) (x (visit i j)) = s i j)
    (m : ℝ) (hl : ∀ i, m ≤ ∑ j, s i j)
    (hp : ∀ k < n, ‖∑ a ∈ (Finset.univ : Finset (ι × Fin 3)).filter
      (fun a => visit a.1 a.2 ≤ k), mass a.1 • (q a.1 * w a.2)‖ ≤ 1) :
    m * (∑ i, mass i) ≤ ∑ k ∈ Finset.range n, ‖x (k+1)-x k‖ := by
  classical
  let v : ι × Fin 3 → ℂ := fun a => mass a.1 • (q a.1 * w a.2)
  have hb : ∑ a, v a = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [v, ← Finset.smul_sum, ← Finset.mul_sum, hw, mul_zero, smul_zero,
      Finset.sum_const_zero]
  have h := finite_sources_work_le x (fun a : ι × Fin 3 => visit a.1 a.2)
    v n 1 (fun a => hv a.1 a.2) hb hp
  have he : (∑ a, dot (v a) (x (visit a.1 a.2))) =
      ∑ i, mass i * (∑ j, s i j) := by
    rw [Fintype.sum_prod_type]
    simp only [v, smul_dot, hs, Finset.mul_sum]
  rw [he, one_mul] at h
  apply le_trans _ h
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left (hl i) (hm i)

end Bellman.Calibration




