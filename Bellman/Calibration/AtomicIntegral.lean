import Bellman.Calibration.Measure
open MeasureTheory
noncomputable section
namespace Bellman.Calibration

/-- A finite list of rotations with repeated and zero masses gives the
same integral as direct weighted summation. The mass is attached to the
rotation, before summing its three support contributions. -/
theorem atomic_integral {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (s : Finset ι) (q : ι → ℂ) (m : ι → ℝ) (hm : ∀ i ∈ s, 0 ≤ m i)
    (f : ℂ → V) :
    (∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (m i) • Measure.dirac (q i))) =
      ∑ i ∈ s, m i • f (q i) := by
  rw [integral_finset_sum_measure]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hm i hi)]
  · intro i _
    exact integrable_dirac.smul_measure ENNReal.ofReal_ne_top

end Bellman.Calibration
