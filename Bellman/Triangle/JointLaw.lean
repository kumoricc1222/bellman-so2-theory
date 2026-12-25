import Bellman.Triangle.FirstContact
import Bellman.Calibration.EqualityMeasure

open Set MeasureTheory Bellman.SO2 Bellman.Calibration
noncomputable section
namespace Bellman.General

/-- Continuous tests on the source marginal are integrable because the
rotation measure is supported on the unit circle. This also applies when
the joint distribution splits ties across multiple contact times. -/
theorem source_law {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [SecondCountableTopology V]
    (π : Measure Ω) (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hu : ∀ᵐ r ∂μ, ‖r‖ = 1) (q : Ω → ℂ) (j : Ω → Fin 3)
    (hm : Measurable (fun w => (q w,j w)))
    (law : π.map (fun w => (q w,j w)) = μ.prod Measure.count)
    (f : ℂ → Fin 3 → V) (hf : ∀ i, Continuous (fun r => f r i)) :
    (∫ w, f (q w) (j w) ∂π) = ∫ r, ∑ i, f r i ∂μ := by
  let F := Function.uncurry f
  have hc : Continuous F := continuous_prod_of_discrete_right.mpr hf
  let ν := μ.prod (Measure.count : Measure (Fin 3))
  have ae : ∀ᵐ z ∂ν, ‖z.1‖ = 1 := by
    apply (Measure.ae_prod_iff_ae_ae
      (isClosed_eq continuous_fst.norm continuous_const).measurableSet).mpr
    exact hu.mono fun r hr => Filter.Eventually.of_forall (fun _ => hr)
  have k := (isCompact_sphere (0 : ℂ) 1).prod (isCompact_univ (X := Fin 3))
  obtain ⟨C,hC⟩ := k.exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable F ν := by
    apply Integrable.mono' (integrable_const C) hc.aestronglyMeasurable
    filter_upwards [ae] with z hz
    exact hC z ⟨by simpa [Metric.mem_sphere] using hz,mem_univ _⟩
  have m := integral_map (μ := π) hm.aemeasurable (f := F) hc.aestronglyMeasurable
  rw [law,integral_prod F hi] at m
  simpa only [F,Function.uncurry,integral_count] using m.symm

/-- The first-contact construction gives actual measurable times for all
three force sources. No differentiability or uniqueness of contact is used. -/
theorem Forest.select_contacts (T : Forest) (P : ℝ → ℂ) (hc : Continuous P)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ τ : ℂ × Fin 3 → ℝ, Measurable τ ∧ ∀ z, τ z ∈ Icc 0 L ∧
      dot (T.source z.1 z.2) (P (τ z)) =
        support (P '' Icc 0 L) (T.source z.1 z.2) := by
  obtain ⟨t,ht,h⟩ := first_contact P hc hL
  have c : Continuous (Function.uncurry T.source) := by
    apply continuous_prod_of_discrete_right.mpr
    intro i
    change Continuous (fun q => T.source q i)
    fin_cases i <;> simp [Forest.source] <;> fun_prop
  exact ⟨_,ht.comp c.measurable,fun z => ⟨(h _).1,(h _).2.1⟩⟩

end Bellman.General
