import Bellman.Calibration.Tail

open MeasureTheory
namespace Bellman.Calibration
open Bellman.SO2

private theorem bounded_integrable {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup V] {f : X → V}
    (hf : AEStronglyMeasurable f μ) (C : ℝ) (hc : ∀ x, ‖f x‖ ≤ C) :
    Integrable f μ := by
  exact memLp_one_iff_integrable.mp (MemLp.of_bound hf C
    (Filter.Eventually.of_forall hc))

private theorem measurable_dot {X : Type*} [MeasurableSpace X] {f g : X → ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => dot (f x) (g x)) := by
  unfold dot
  fun_prop

/-- Bounded measurable data on finite time and source spaces satisfy the
    section and product hypotheses of the triangular Fubini identity. -/
theorem tail_integrability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (τ : Ω → ℝ) (d : ℝ → ℂ) (v : Ω → ℂ)
    (hτ : Measurable τ) (hd : Measurable d) (hv : Measurable v)
    (D V : ℝ) (hd' : ∀ s, ‖d s‖ ≤ D) (hv' : ∀ ω, ‖v ω‖ ≤ V) :
    (∀ s, Integrable (fun ω => if s < τ ω then v ω else 0) μ) ∧
    (∀ ω, Integrable (fun s => if s < τ ω then d s else 0) ν) ∧
    Integrable (Function.uncurry
      (fun s ω => if s < τ ω then dot (d s) (v ω) else 0)) (ν.prod μ) := by
  classical
  have hD : 0 ≤ D := (norm_nonneg (d 0)).trans (hd' 0)
  refine ⟨?_, ?_, ?_⟩
  · intro s
    apply bounded_integrable
      ((Measurable.ite (measurableSet_lt measurable_const hτ) hv measurable_const).aestronglyMeasurable) V
    intro ω
    split_ifs with h
    · exact hv' ω
    · simpa using (norm_nonneg (v ω)).trans (hv' ω)
  · intro ω
    apply bounded_integrable
      ((Measurable.ite (measurableSet_lt measurable_id measurable_const) hd measurable_const).aestronglyMeasurable) D
    intro s
    split_ifs with h
    · exact hd' s
    · simpa using hD
  · have hset : MeasurableSet {p : ℝ × Ω | p.1 < τ p.2} :=
      measurableSet_lt measurable_fst (hτ.comp measurable_snd)
    have hm : Measurable (Function.uncurry
        (fun s ω => if s < τ ω then dot (d s) (v ω) else 0)) :=
      Measurable.ite hset
        (measurable_dot (hd.comp measurable_fst) (hv.comp measurable_snd)) measurable_const
    apply bounded_integrable hm.aestronglyMeasurable (D*V)
    rintro ⟨s,ω⟩
    change ‖(if s < τ ω then dot (d s) (v ω) else 0 : ℝ)‖ ≤ D*V
    split_ifs with h
    · rw [Real.norm_eq_abs]
      exact (abs_dot_le _ _).trans (mul_le_mul (hd' s) (hv' ω) (norm_nonneg _) hD)
    · simp [mul_nonneg hD ((norm_nonneg (v ω)).trans (hv' ω))]

end Bellman.Calibration

