import Bellman.Triangle.SourceChord
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open Set MeasureTheory Bellman.SO2
noncomputable section
namespace Bellman.General

/-- The lifted argument is Borel, including the choice at the seam. -/
theorem measurable_liftAngle (c : ℝ) : Measurable (liftAngle c) := by
  intro S hS
  let p := 2*Real.pi
  have hp : 0 < p := mul_pos two_pos Real.pi_pos
  have eq : liftAngle c ⁻¹' S = ⋃ k : ℤ, (fun v : ℂ => v.arg - k • p) ⁻¹'
      (S ∩ Ioc c (c+p)) := by
    ext v
    simp only [mem_preimage,mem_iUnion,mem_inter_iff]
    constructor
    · intro h
      obtain ⟨hw,k,he⟩ := (toIocMod_eq_iff hp (a := c) (b := v.arg)
        (c := liftAngle c v)).mp rfl
      exact ⟨k,by rw [sub_eq_iff_eq_add.mpr he]; exact ⟨h,hw⟩⟩
    · rintro ⟨k,hs,hw⟩
      have he : liftAngle c v = v.arg - k • p :=
        (toIocMod_eq_iff hp).mpr ⟨hw,k,(sub_add_cancel _ _).symm⟩
      rwa [he]
  rw [eq]
  exact MeasurableSet.iUnion fun _ => (Complex.measurable_arg.sub measurable_const)
    (hS.inter measurableSet_Ioc)

theorem Forest.measurable_lifted_ray (T : Forest) (c : ℝ) :
    Measurable (liftAngle c ∘ T.ray) := by
  apply (measurable_liftAngle c).comp
  apply Continuous.measurable
  apply continuous_prod_of_discrete_right.mpr
  intro i
  change Continuous (fun q => T.source q i)
  fin_cases i <;> simp [Forest.source] <;> fun_prop

/-- The pushforward of a vector load on any angular set. This definition
retains the original source variable, so no density wrt Lebesgue is needed. -/
def angularLoad {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (θ : Ω → ℝ)
    (F : Ω → ℂ) (s : Set ℝ) := ∫ w in θ ⁻¹' s, F w ∂μ

/-- Decompose an integral cut into the open arc and the two exact
endpoint allocations. A cut coinciding with the seam counts its atom once. -/
theorem profile_load {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c : ℝ) (θ : Ω → ℝ) (V : Ω → ℂ) (F : ℂ → Ω → ℂ)
    (pre : List ℂ) (t : ℝ) (ht : t ≤ c+2*Real.pi)
    (hm : Measurable θ) (hv : Integrable V μ)
    (hi : Integrable (fun w => (pre.map (fun z => F z w)).sum) μ) :
    profile μ c θ V F pre t = angularLoad μ θ V (Iio t) +
      angularLoad μ θ (fun w => (pre.map (fun z => F z w)).sum) {t,c+2*Real.pi} := by
  let E : Set ℝ := {t,c+2*Real.pi}
  have he : MeasurableSet E := (Set.toFinite E).measurableSet
  unfold angularLoad
  rw [← integral_indicator (hm measurableSet_Iio),← integral_indicator (hm he),
    ← integral_add (hv.indicator (hm measurableSet_Iio)) (hi.indicator (hm he))]
  apply integral_congr_ae
  filter_upwards [] with w
  by_cases h : θ w < t
  · have h' := h.trans_le ht
    simp [Set.indicator,E,h,h.ne,h'.ne]
  · simp [Set.indicator,E,h]

end Bellman.General
