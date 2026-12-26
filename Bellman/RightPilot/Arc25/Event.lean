import Bellman.RightPilot.Arc25.Crossing
import Bellman.RightPilot.Arc25.ArcSlope
import Bellman.RightPilot.Arc25.ZSlope

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.Specialization
namespace Bellman.RightPilot.Arc25.Atlas

/-- The sign change is strict even for arbitrarily close parameters.
This proof compares secants and needs no differentiability of the selected root. -/
theorem gap_increasing :
    StrictMonoOn (fun z => arcLength z - totalLength z) (Icc (2377/10000 : ℝ) (119/500)) := by
  intro x hx y hy h
  have hA := arc_lower_secant (by linarith only [hx.1] : 237/1000 ≤ x) h.le hy.2
  have hZ := totalLength_upper_secant hx hy h.le
  dsimp
  linarith only [hA,hZ,h]

theorem unique_crossing :
    ∃! z : ℝ, z ∈ Ioo (2377/10000:ℝ) (119/500) ∧ arcLength z = totalLength z := by
  obtain ⟨z,hz,he⟩ := crossing_exists
  refine ⟨z,⟨hz,he⟩,?_⟩
  rintro w ⟨hw,h⟩
  exact gap_increasing.injOn (Ioo_subset_Icc_self hw) (Ioo_subset_Icc_self hz)
    (by simp only [h,he,sub_self])

/-- The equality parameter of the two feasible lengths in this bracket. -/
noncomputable def crossing : ℝ := Classical.choose unique_crossing.exists

theorem crossing_spec : crossing ∈ Ioo (2377/10000 : ℝ) (119/500) ∧
    arcLength crossing = totalLength crossing :=
  Classical.choose_spec unique_crossing.exists

theorem arc_shorter_iff {z : ℝ} (hz : z ∈ Icc (2377/10000 : ℝ) (119/500)) :
    arcLength z < totalLength z ↔ z < crossing := by
  have h := gap_increasing.lt_iff_lt hz (Ioo_subset_Icc_self crossing_spec.1)
  simpa only [crossing_spec.2,sub_self,sub_neg] using h

theorem z_shorter_iff {z : ℝ} (hz : z ∈ Icc (2377/10000 : ℝ) (119/500)) :
    totalLength z < arcLength z ↔ crossing < z := by
  have h := gap_increasing.lt_iff_lt (Ioo_subset_Icc_self crossing_spec.1) hz
  simpa only [crossing_spec.2,sub_self,sub_pos] using h

theorem shorter_eq {z : ℝ} (hz : z ∈ Icc (2377/10000 : ℝ) (119/500)) :
    shorter z = if z ≤ crossing then arcPath z else zPath z := by
  have h : arcLength z ≤ totalLength z ↔ z ≤ crossing := by
    simpa only [not_lt] using not_congr (z_shorter_iff hz)
  simp only [shorter,h]

theorem strict_comparison {z : ℝ} (hz : z ∈ Icc (2377/10000 : ℝ) (119/500)) :
    (z < crossing → value z < totalLength z) ∧
    (crossing < z → value z < arcLength z) := by
  have h := value_le_min (by linarith only [hz.1] : 1/5 ≤ z) hz.2
  exact ⟨fun e => (h.trans (min_le_left _ _)).trans_lt ((arc_shorter_iff hz).mpr e),
    fun e => (h.trans (min_le_right _ _)).trans_lt ((z_shorter_iff hz).mpr e)⟩

end Bellman.RightPilot.Arc25.Atlas
