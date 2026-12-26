import Bellman.SO2.S27.Support
import Bellman.SO2.S28.Global

namespace Bellman.SO2.S27
open Set
open scoped ENNReal

/-- The seven-line length at the shared slot event is the globally
optimal length, including the collapsed pair of straight segments. -/
theorem exact_at_right (z : Icc (1/4 : ℝ) S28.e27) (hz : (z : ℝ) = S28.e27) :
    optimum z = ENNReal.ofReal (S28.s27Length z (branchAngles z).1 (branchAngles z).2) := by
  let w : Icc S28.e27 S29.e28 := ⟨S28.e27,le_rfl,S28.e27_lt_e28.le⟩
  have hθ := branch_matches_s28 z w hz rfl
  have hW : (w : ℝ) = (z : ℝ) := hz.symm
  rw [hθ,← hW]
  exact (S28.exact_optimum w).trans ((S28.length_candidate w).symm.trans
    (S28.left_event_length_matches_s27 rfl))

theorem candidate_optimal_at_right (z : Icc (1/4 : ℝ) S28.e27) (hz : (z : ℝ) = S28.e27) :
    EscapesAt z (candidate z) ∧
      ∀ γ, Rectifiable γ → EscapesAt z γ → length (candidate z) ≤ length γ := by
  refine ⟨candidate_escapes z,fun γ hr he => ?_⟩
  rw [length_candidate,← exact_at_right z hz]
  exact sInf_le ⟨γ,he,hr,rfl⟩

#print axioms Bellman.SO2.S27.exact_at_right

end Bellman.SO2.S27
