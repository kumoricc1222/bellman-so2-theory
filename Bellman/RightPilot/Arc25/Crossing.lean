import Bellman.RightPilot.Arc25.Minimum
import Bellman.RightPilot.Arc25.EndpointBounds
import Bellman.RightPilot.Arc25.GlobalContinuity
import Bellman.RightPilot.Arc25.ZCompare
import Bellman.RightPilot.Arc25.ZContinuous

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.Specialization
namespace Bellman.RightPilot.Arc25.Atlas

theorem arc_wins_left : arcLength (2377/10000) < totalLength (2377/10000) :=
  arc_left.trans totalLength_left_bound

theorem z_wins_right : totalLength (119/500) < arcLength (119/500) :=
  totalLength_right_bound.trans arc_right

/-- An explicit obstruction to extending the three-segment solution. -/
theorem value_lt_z_left : value (2377/10000) < totalLength (2377/10000) :=
  ((value_le_min (by norm_num) (by norm_num)).trans (min_le_left _ _)).trans_lt arc_wins_left

theorem crossing_exists :
    ∃ z ∈ Ioo (2377/10000:ℝ) (119/500), arcLength z = totalLength z := by
  have ha : ContinuousOn arcLength (Icc (2377/10000:ℝ) (119/500)) :=
    arcLength_continuous.mono (Icc_subset_Icc (by norm_num) le_rfl)
  obtain ⟨z,hz,h⟩ := intermediate_value_Icc (by norm_num : (2377/10000:ℝ) ≤ 119/500)
    (ha.sub totalLength_continuousOn)
    (show (0:ℝ) ∈ Icc (arcLength (2377/10000) - totalLength (2377/10000))
      (arcLength (119/500) - totalLength (119/500)) from
      ⟨(sub_neg.mpr arc_wins_left).le,(sub_pos.mpr z_wins_right).le⟩)
  have eq : arcLength z = totalLength z := sub_eq_zero.mp h
  refine ⟨z,⟨hz.1.lt_of_ne ?_, hz.2.lt_of_ne ?_⟩,eq⟩
  · rintro rfl
    exact arc_wins_left.ne eq
  · rintro rfl
    exact z_wins_right.ne eq.symm

end Bellman.RightPilot.Arc25.Atlas
