import Bellman.Calibration.Assignment
import Bellman.Calibration.AtomicIntegral

open Set MeasureTheory Bellman.SO2
noncomputable section
namespace Bellman.Calibration

/-- Replace a split atom by a finite product of visits at the same
rotation. The product weights have the three prescribed marginals. -/
theorem split_atom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Fin 3 → ι → ℝ) (hn : ∀ j i, 0 ≤ a j i)
    (one : ∀ j, ∑ i, a j i = 1) :
    ∃ m : ι × ι × ι → ℝ, (∀ z, 0 ≤ m z) ∧ (∑ z, m z) = 1 ∧
      (∀ j i, (∑ z, if (![z.1,z.2.1,z.2.2] : Fin 3 → ι) j = i then m z else 0) = a j i) ∧
      ∀ z, m z ≠ 0 → ∀ j, a j ((![z.1,z.2.1,z.2.2] : Fin 3 → ι) j) ≠ 0 := by
  let m (z : ι × ι × ι) := a 0 z.1 * a 1 z.2.1 * a 2 z.2.2
  refine ⟨m,fun z => mul_nonneg (mul_nonneg (hn _ _) (hn _ _)) (hn _ _),?_,?_,?_⟩
  · simp only [m,Fintype.sum_prod_type,← Finset.mul_sum,one,mul_one]
  · intro j i
    fin_cases j <;> simp [m,Fintype.sum_prod_type,← Finset.mul_sum,one,
      Finset.sum_ite_irrel,← Finset.sum_mul]
  · intro z h j
    fin_cases j <;> intro e <;> simp at e <;> simp [m,e] at h

end Bellman.Calibration
