import Bellman.RightPilot.Arc24.Branch
import Bellman.RightPilot.Arc24.Contact
import Bellman.RightPilot.Arc24.ContactBounds

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Band
open Arc25 Continue25.Contact
noncomputable section

theorem threshold_mem : threshold ∈ interval := by
  exact ⟨le_trans (by norm_num : (21/100:ℝ) ≤ 213/1000) threshold_spec.1.1.le,
    threshold_spec.1.2.le⟩

/-- Identification of the continuous branch at the force threshold.
The angles come from the incoming unit tangent and the arc start of S25. -/
theorem at_threshold :
    selected threshold =
      ![incomingAngle (Atlas.selected threshold 0) (Atlas.selected threshold 1),
        Atlas.selected threshold 2, 0] := by
  have hb := selected_contact_bounds threshold_spec.1.1.le threshold_spec.1.2.le
  apply (unique threshold_mem).unique (spec threshold_mem)
  refine ⟨domain.mpr ⟨?_,?_,rfl⟩, contact_root.2.1⟩
  · exact Icc_subset_Icc (by norm_num) (by norm_num) hb.1
  · exact Icc_subset_Icc (by norm_num) (by norm_num) hb.2

end
end Bellman.RightPilot.Arc24.Band
