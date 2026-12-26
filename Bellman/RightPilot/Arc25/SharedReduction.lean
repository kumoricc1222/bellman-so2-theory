import Bellman.RightPilot.Arc25.GroupEleven
import Bellman.RightPilot.Arc25.RefinedSupport
import Bellman.RightPilot.Arc25.Minimum
import Bellman.RightPilot.Arc25.SharedMass
import Bellman.RightPilot.RefinedSolution

open Set Bellman.SO2 Bellman.SO2.S26
open scoped ENNReal
namespace Bellman.RightPilot.Arc25
noncomputable section

def jointMass (z : ℝ) := min (mass z (Gap.P z) (Gap.r z) (Gap.s z)) (s26Mass z)

theorem joint_length {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    legA z * legB z * jointMass z = min (Atlas.arcLength z) (totalLength z) := by
  have h := mul_pos (legA_pos hz.2) (legB_pos hz.1)
  rw [jointMass,mul_min_of_nonneg _ _ h.le,s26Mass,mul_div_cancel₀ _ h.ne']
  rfl

theorem group_eleven {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    Refined.DirectAt z (jointMass z) 11 := by
  intro xs A hn he hmin m hm hl pt hp hmem hf _ ht hc
  have hs := Gap.refined_mark_support (by linarith only [lo]) hi A hp hmem hf ht
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hm).trans
    (Gap.refined_arc_lower lo hi hn he hmin hl (pt := pt) hs hc)

/-- Reduction on the shared interval. The entire group with index 11
is discharged by the continuous arc calibration. -/
theorem solve_shared_of_certificates {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500)
    (fixed : ∀ g < 11, Refined.FixedAt z (jointMass z) g)
    (weights : ∀ σ ∈ Icc (0:ℝ) (S28.theta z), ∃ w, ValidWeights z σ w) :
    Solves z (Atlas.shorter z) (min (Atlas.arcLength z) (totalLength z)) := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [lo],by linarith only [hi]⟩
  have h15 : 1/5 ≤ z := by linarith only [lo]
  have hq : z ≤ 1/4 := by linarith only [hi]
  apply Atlas.solves_of_min_lower h15 hi
  intro γ hγ he
  rw [← ENNReal.ofReal_le_iff_le_toReal hγ,← joint_length hz]
  refine Refined.lower_of_groups h15 hq (shared_mass_bound lo hi)
    (min_le_right _ _) ?_ weights γ hγ he
  intro g hg
  by_cases h : g < 11
  · exact .inl (fixed g h)
  · have : g = 11 := by omega
    subst g
    exact .inr (group_eleven lo hi)

end
end Bellman.RightPilot.Arc25
