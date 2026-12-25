import Bellman.Triangle.GridCertificate
import Bellman.Triangle.ContactPlan
import Bellman.Calibration.Contacts

open Set MeasureTheory Bellman.SO2 Bellman.Calibration
open scoped Classical
noncomputable section
namespace Bellman.General

abbrev Direction := {q : ℂ // ‖q‖ = 1}

def retractCircle (q : ℂ) : Direction := ⟨unitRotation q,unitRotation_unit q⟩

theorem measurable_retract : Measurable retractCircle :=
  unitRotation_measurable.subtype_mk

theorem circle_measures (μ : Measure ℂ) (hu : ∀ᵐ q ∂μ, ‖q‖ = 1)
    (ν : Measure Direction) :
    (μ.map retractCircle).map Subtype.val = μ ∧
    (ν.map Subtype.val).map retractCircle = ν ∧
    (∀ᵐ q ∂ν.map Subtype.val, ‖q‖ = 1) ∧
    (ν.map Subtype.val).real univ = ν.real univ := by
  have hm : Measurable (Subtype.val : Direction → ℂ) := measurable_subtype_coe
  refine ⟨?_,?_,?_,?_⟩
  · rw [Measure.map_map hm measurable_retract]
    exact (Measure.map_congr (unitRotation_ae μ hu)).trans Measure.map_id
  · rw [Measure.map_map measurable_retract hm]
    have eq : retractCircle ∘ (Subtype.val : Direction → ℂ) = id := by
      funext q
      apply Subtype.ext
      simp [retractCircle,unitRotation,q.property]
    rw [eq,Measure.map_id]
  · exact (ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_id.norm
      measurable_const)).mpr (Filter.Eventually.of_forall fun q => q.property)
  · simp [Measure.real,Measure.map_apply hm]

namespace Forest

/-- Every allocation on the actual rotation circle has an everywhere
legal measurable extension, preserving every force integral. -/
theorem extend_circle (T : Forest) {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (x : ι → ℂ) (a : Direction → Fin 3 → ι → ℝ)
    (ha : ∀ j i, Measurable (fun q => a q j i))
    (hn : ∀ q j i, 0 ≤ a q j i) (hs : ∀ q j, ∑ i, a q j i = 1)
    (hmax : ∀ q j i, a q j i ≠ 0 → ∀ k,
      dot (T.source q.val j) (x k) ≤ dot (T.source q.val j) (x i)) :
    ∃ b : ℂ → Fin 3 → ι → ℝ, (∀ j i, Measurable (fun q => b q j i)) ∧
      (∀ q j i, 0 ≤ b q j i) ∧ (∀ q j, ∑ i, b q j i = 1) ∧
      (∀ q j i, b q j i ≠ 0 →
        dot (T.source q j) (x i) = support (range x) (T.source q j)) ∧
      (∀ q : Direction, b q.val = a q) ∧
      ∀ (ν : Measure Direction) (i : ι),
        (∫ q, assigned (T.source q) (b q) i ∂ν.map Subtype.val) =
          ∫ q, assigned (T.source q.val) (a q) i ∂ν := by
  let f := fun (j : Fin 3) (i : ι) (q : ℂ) => dot (T.source q j) (x i)
  have meas (j : Fin 3) (i : ι) : Measurable (f j i) := by
    have c : Continuous (f j i) := by
      unfold f
      fin_cases j <;> simp [source,dot] <;> fun_prop
    exact c.measurable
  let b := fun (q : ℂ) (j : Fin 3) (i : ι) =>
    if ‖q‖ = 1 then a (retractCircle q) j i else contactWeight (f j) i q
  have mb (j : Fin 3) (i : ι) : Measurable (fun q => b q j i) :=
    Measurable.ite (measurableSet_eq_fun measurable_id.norm measurable_const)
      ((ha j i).comp measurable_retract) (measurable_contactWeight _ (meas j) i)
  have eq (q : Direction) : b q.val = a q := by
    have e : retractCircle q.val = q := by
      apply Subtype.ext
      simp [retractCircle,unitRotation,q.property]
    funext j i
    simp [b,q.property,e]
  refine ⟨b,mb,?_,?_,?_,eq,?_⟩
  · intro q j i
    by_cases h : ‖q‖ = 1
    · simpa only [b,if_pos h] using hn (retractCircle q) j i
    · simp only [b,if_neg h,contactWeight]
      split <;> norm_num
  · intro q j
    by_cases h : ‖q‖ = 1
    · simpa only [b,if_pos h] using hs (retractCircle q) j
    · simpa only [b,if_neg h] using contactWeight_sum (f j) q
  · intro q j i h
    apply le_antisymm (dot_le_support (finite_range x).isCompact (mem_range_self _) _)
    apply support_le (range_nonempty _)
    rintro _ ⟨k,rfl⟩
    by_cases unit : ‖q‖ = 1
    · have e : b q = a ⟨q,unit⟩ := eq ⟨q,unit⟩
      rw [e] at h
      exact hmax ⟨q,unit⟩ j i h k
    · exact contactWeight_support (f j) i q (by simpa only [b,if_neg unit] using h) k
  · intro ν i
    rw [integral_map measurable_subtype_coe.aemeasurable
      (measurable_assigned T b mb i).aestronglyMeasurable]
    simp_rw [eq]

end Forest
end Bellman.General
