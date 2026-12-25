import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Order

open MeasureTheory Set
namespace Bellman.Calibration

/-- The set of maximizers in a finite list of measurable projections. -/
def wins {Ω ι : Type*} (f : ι → Ω → ℝ) (i : ι) : Set Ω :=
  {ω | ∀ j, f j ω ≤ f i ω}

theorem measurableSet_wins {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (f : ι → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (i : ι) :
    MeasurableSet (wins f i) := by
  have he : wins f i = ⋂ j, {ω | f j ω ≤ f i ω} := by
    ext ω
    simp [wins]
  rw [he]
  exact MeasurableSet.iInter fun j => measurableSet_le (hf j) (hf i)

/-- Resolve ties by the first index. -/
def firstWin {Ω ι : Type*} [LT ι] (f : ι → Ω → ℝ) (i : ι) : Set Ω :=
  {ω | ω ∈ wins f i ∧ ∀ j < i, ω ∉ wins f j}

theorem measurableSet_firstWin {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    [LT ι] (f : ι → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (i : ι) :
    MeasurableSet (firstWin f i) := by
  have he : firstWin f i = wins f i ∩ ⋂ j, ⋂ (_ : j < i), (wins f j)ᶜ := by
    ext ω
    simp [firstWin]
  rw [he]
  exact (measurableSet_wins f hf i).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_wins f hf j).compl)

theorem exists_unique_firstWin {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    [LinearOrder ι] (f : ι → Ω → ℝ) (ω : Ω) :
    ∃! i, ω ∈ firstWin f i := by
  classical
  let s := (Finset.univ : Finset ι).filter (fun i => ω ∈ wins f i)
  have hs : s.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
      (fun i => f i ω) Finset.univ_nonempty
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => hi j (Finset.mem_univ _)⟩⟩
  let i := s.min' hs
  have hi : i ∈ s := Finset.min'_mem _ _
  have hi' : ω ∈ firstWin f i := by
    refine ⟨(Finset.mem_filter.mp hi).2, ?_⟩
    intro j hj hw
    have hj' : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    exact (not_lt_of_ge (Finset.min'_le _ _ hj')) hj
  refine ⟨i, hi', ?_⟩
  intro j hj
  rcases lt_trichotomy j i with h | h | h
  · exact False.elim (hi'.2 j h hj.1)
  · exact h
  · exact False.elim (hj.2 i h hi'.1)

noncomputable def contactWeight {Ω ι : Type*} [LinearOrder ι]
    (f : ι → Ω → ℝ) (i : ι) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ firstWin f i then 1 else 0

theorem measurable_contactWeight {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] [LinearOrder ι] (f : ι → Ω → ℝ)
    (hf : ∀ i, Measurable (f i)) (i : ι) : Measurable (contactWeight f i) := by
  classical
  exact Measurable.ite (measurableSet_firstWin f hf i) measurable_const measurable_const

theorem contactWeight_sum {Ω ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (f : ι → Ω → ℝ) (ω : Ω) : ∑ i, contactWeight f i ω = 1 := by
  classical
  obtain ⟨i, hi, hu⟩ := exists_unique_firstWin f ω
  rw [Finset.sum_eq_single i]
  · simp [contactWeight, hi]
  · intro j _ hji
    have hj : ω ∉ firstWin f j := fun hj => hji (hu j hj)
    simp [contactWeight, hj]
  · simp

theorem contactWeight_support {Ω ι : Type*} [LinearOrder ι] (f : ι → Ω → ℝ)
    (i : ι) (ω : Ω) (hi : contactWeight f i ω ≠ 0) (j : ι) :
    f j ω ≤ f i ω := by
  classical
  by_cases h : ω ∈ firstWin f i
  · exact h.1 j
  · exact False.elim (hi (by simp [contactWeight, h]))
end Bellman.Calibration

