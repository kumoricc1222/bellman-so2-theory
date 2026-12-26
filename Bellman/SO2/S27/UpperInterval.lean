import Bellman.SO2.S27.UpperExact
import Bellman.SO2.S27.UpperChecks
import Bellman.SO2.S27.RightEndpoint

namespace Bellman.SO2.S27
open Set

/-- The terminal subinterval of the S27 branch, including its slot endpoint. -/
theorem exact_upper (z : Icc (1/4 : ℝ) S28.e27) (hz : (1529/5000:ℝ) ≤ z) :
    optimum z = ENNReal.ofReal (S28.s27Length z (branchAngles z).1 (branchAngles z).2) := by
  rcases eq_or_lt_of_le z.2.2 with he | he
  · exact exact_at_right z he
  rw [← length_candidate]
  obtain ⟨r,_,hZ,hr⟩ := exists_upperRow z hz
  have hBand : (z:ℝ) ∈ S28.parameterBand := by
    unfold S28.parameterBand
    exact ⟨by linarith only [hz],by linarith only [he,S28.e27_mem_Ioo.2]⟩
  simp only [UpperRow.check,Bool.and_eq_true_iff] at hr
  rcases hr with ⟨⟨⟨⟨hT,hL⟩,hcount⟩,hProper⟩,hforest⟩
  have h := r.forestCheck_sound z hZ hT hforest
  exact exact_of_anyJ_row z (by linarith only [hz]) he hBand hZ hT hL
    (of_decide_eq_true hcount) hProper r.weights h.1 h.2.1 h.2.2

end Bellman.SO2.S27
