import Bellman.RightPilot.Arc25.SupportChain

open Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

/-- A chronological cut whose sources form the difference of two nested
cyclic prefixes. -/
theorem cutPrefix_nested {ι : Type*} [Fintype ι] [DecidableEq ι]
    (load : ι → ℂ) (visit : ι → ℕ) (j : ℕ) (U V : Finset ι) (hUV : U ⊆ V)
    (hcut : ∀ i, visit i ≤ j ↔ i ∈ V ∧ i ∉ U) :
    cutPrefix load visit j = (∑ i ∈ V, load i) - ∑ i ∈ U, load i := by
  classical
  have he : Finset.univ.filter (fun i => visit i ≤ j) = V \ U := by
    ext i
    simpa using hcut i
  unfold cutPrefix
  rw [he]
  exact eq_sub_iff_add_eq.mpr (Finset.sum_sdiff hUV)

/-- The complementary cut has the opposite orientation when the total load
vanishes. -/
theorem cutPrefix_nested_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (load : ι → ℂ) (visit : ι → ℕ) (j : ℕ) (U V : Finset ι) (hUV : U ⊆ V)
    (hbal : ∑ i, load i = 0) (hcut : ∀ i, visit i ≤ j ↔ ¬ (i ∈ V ∧ i ∉ U)) :
    cutPrefix load visit j = (∑ i ∈ U, load i) - ∑ i ∈ V, load i := by
  classical
  have he : Finset.univ.filter (fun i => visit i ≤ j) = Finset.univ \ (V \ U) := by
    ext i
    simpa using hcut i
  have hs := Finset.sum_sdiff (f := load) (Finset.subset_univ (V \ U))
  have ht := Finset.sum_sdiff (f := load) hUV
  unfold cutPrefix
  rw [he]
  rw [hbal] at hs
  linear_combination hs - ht

namespace Gap

/-- Replace the numerical cut identity by membership in a nested block or
its complement. The two enclosing states are the corresponding block sums. -/
theorem realizesCut_of_nested {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ℝ} (load : ι → ℂ) (visit : ι → ℕ) (j : ℕ) (U V : Finset ι)
    (hUV : U ⊆ V) (hbal : ∑ i, load i = 0)
    (hcut : (∀ i, visit i ≤ j ↔ i ∈ V ∧ i ∉ U) ∨
      (∀ i, visit i ≤ j ↔ ¬ (i ∈ V ∧ i ∉ U)))
    {a b : Fin 23} (hab : a ≤ b) (hm : AllowedPair a b)
    (hu : Encloses z a (∑ i ∈ U, load i)) (hv : Encloses z b (∑ i ∈ V, load i)) :
    RealizesCut z 0 (cutPrefix load visit j) := by
  classical
  refine ⟨a,b,hab,hm,_,_,hu,hv,?_⟩
  rcases hcut with h|h
  · left
    rw [cutPrefix_nested load visit j U V hUV h]
    simp
  · right
    rw [cutPrefix_nested_compl load visit j U V hUV hbal h]
    simp

end Gap
end
end Bellman.RightPilot.Arc25
