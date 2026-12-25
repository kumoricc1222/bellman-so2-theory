import Bellman.Triangle.RescaleGrid
import Mathlib.MeasureTheory.Measure.Regular

open Set Filter MeasureTheory Topology
noncomputable section
namespace Bellman.General

/-- Points carrying positive singleton mass. -/
def atoms {α : Type*} [MeasurableSpace α] (μ : Measure α) : Set α :=
  {x | 0 < μ {x}}

theorem countable_atoms {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [SFinite μ] : (atoms μ).Countable := by
  exact Measure.countable_meas_pos_of_disjoint_iUnion
    (fun x => measurableSet_singleton x)
    (fun x y h => disjoint_singleton.mpr h)

/-- Any finite measure has a finite protected subset of atoms with arbitrarily
small remaining atomic mass. -/
theorem finite_atomic_tail {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] {ε : ENNReal} (hε : 0 < ε) :
    ∃ F : Finset α, (↑F : Set α) ⊆ atoms μ ∧ μ ((atoms μ) \ (↑F : Set α)) < ε := by
  classical
  by_cases h : (atoms μ).Nonempty
  · obtain ⟨f,hf⟩ := (countable_atoms μ).exists_eq_range h
    let s : ℕ → Set α := fun n => atoms μ \ f '' Iio n
    have hs (n : ℕ) : MeasurableSet (s n) :=
      (countable_atoms μ).measurableSet.diff (((finite_Iio n).countable).image f).measurableSet
    have hm : Antitone s := by
      intro i j hij x hx
      exact ⟨hx.1,fun e => hx.2 (image_mono (Iio_subset_Iio hij) e)⟩
    have hi : (⋂ n, s n) = ∅ := by
      ext x
      simp only [mem_iInter, mem_empty_iff_false, iff_false]
      intro hx
      have ha : x ∈ atoms μ := (hx 0).1
      rw [hf] at ha
      obtain ⟨n,rfl⟩ := ha
      exact (hx (n+1)).2 ⟨n,by simp,rfl⟩
    have ht := tendsto_measure_iInter_atTop (fun n => (hs n).nullMeasurableSet) hm
      ⟨0,measure_ne_top μ _⟩
    rw [hi,measure_empty] at ht
    obtain ⟨n,hn⟩ := (ht.eventually_lt_const hε).exists
    refine ⟨(Finset.range n).image f,?_,?_⟩
    · intro x hx
      rw [hf]
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact mem_range_self _
    · have he : (↑((Finset.range n).image f) : Set α) = f '' Iio n := by
        ext x
        simp
      rw [he]
      exact hn
  · refine ⟨∅,by simp,?_⟩
    simpa [not_nonempty_iff_eq_empty.mp h] using hε

/-- Restricting away from all atoms leaves a measure with zero singleton mass. -/
theorem nonatomic_remainder {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) (x : α) : (μ.restrict (atoms μ)ᶜ) {x} = 0 := by
  classical
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  by_cases h : x ∈ atoms μ
  · have he : {x} ∩ (atoms μ)ᶜ = ∅ := by ext y; simp_all
    rw [he,measure_empty]
  · have he : {x} ∩ (atoms μ)ᶜ = {x} := by ext y; simp_all
    rw [he]
    exact nonpos_iff_eq_zero.mp (not_lt.mp h)

end Bellman.General






