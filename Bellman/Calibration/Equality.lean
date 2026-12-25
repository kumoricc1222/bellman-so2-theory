import Bellman.SO2.Model
import Mathlib.Tactic.FieldSimp

namespace Bellman.Calibration
open Bellman.SO2

/-- Equality in the unit-force work bound on a nonzero step. -/
theorem unit_force_equality (q d : ℂ) (hq : ‖q‖ ≤ 1) (hd : d ≠ 0) :
    dot q d = ‖d‖ ↔ q = ‖d‖⁻¹ • d := by
  have hd' : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let u := ‖d‖⁻¹ • d
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, hd'.ne']
  constructor
  · intro h
    have hqu : dot q u = 1 := by
      change dot q (‖d‖⁻¹ • d) = 1
      rw [dot_smul, h]
      exact inv_mul_cancel₀ hd'.ne'
    have hsq : ‖q-u‖ ^ 2 ≤ 0 := by
      rw [← dot_self, sub_dot, dot_sub, dot_sub, dot_comm u q, hqu,
        dot_self q, dot_self u, hu]
      nlinarith [norm_nonneg q]
    have hz : ‖q-u‖ = 0 := by nlinarith [norm_nonneg (q-u)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  · intro h
    rw [h, smul_dot, dot_self]
    field_simp <;> ring

/-- Equality in a finite collection of step bounds is stepwise equality. -/
theorem sum_work_eq_iff {ι : Type*} [Fintype ι] (q d : ι → ℂ)
    (hq : ∀ i, ‖q i‖ ≤ 1) :
    (∑ i, dot (q i) (d i)) = (∑ i, ‖d i‖) ↔
      ∀ i, d i ≠ 0 → q i = ‖d i‖⁻¹ • d i := by
  classical
  have hl (i : ι) : dot (q i) (d i) ≤ ‖d i‖ :=
    (dot_le _ _).trans (by
      simpa using mul_le_mul_of_nonneg_right (hq i) (norm_nonneg (d i)))
  rw [Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) => hl i)]
  constructor
  · intro h i hi
    exact (unit_force_equality _ _ (hq i) hi).mp (h i (Finset.mem_univ _))
  · intro h i _
    by_cases hi : d i = 0
    · simp [hi]
    · exact (unit_force_equality _ _ (hq i) hi).mpr (h i hi)

end Bellman.Calibration

