import Bellman.RightPilot.Arc25.Event
import Bellman.RightPilot.Arc25.ZShared

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.Specialization
namespace Bellman.RightPilot.Arc25.Atlas

/-- Quantitative separation throughout the shared certificate range. -/
theorem gap_growth {x y : ℝ} (hx : x ∈ Icc (237/1000:ℝ) (119/500))
    (hy : y ∈ Icc (237/1000:ℝ) (119/500)) (h : x ≤ y) :
    (y-x)/100 ≤ (arcLength y - totalLength y) - (arcLength x - totalLength x) := by
  linarith only [arc_lower_secant hx.1 h hy.2, totalLength_shared_upper_secant hx hy h]

theorem shared_gap_increasing :
    StrictMonoOn (fun z => arcLength z - totalLength z) (Icc (237/1000 : ℝ) (119/500)) := by
  intro x hx y hy h
  dsimp
  linarith only [gap_growth hx hy h.le,h]

theorem shared_crossing {z : ℝ} (hz : z ∈ Icc (237/1000 : ℝ) (119/500)) :
    (arcLength z < totalLength z ↔ z < crossing) ∧
    (arcLength z = totalLength z ↔ z = crossing) ∧
    (totalLength z < arcLength z ↔ crossing < z) := by
  have hc : crossing ∈ Icc (237/1000 : ℝ) (119/500) :=
    ⟨by linarith only [crossing_spec.1.1],crossing_spec.1.2.le⟩
  have l := shared_gap_increasing.lt_iff_lt hz hc
  have r := shared_gap_increasing.lt_iff_lt hc hz
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · simpa only [crossing_spec.2,sub_self,sub_neg] using l
  · intro h
    exact shared_gap_increasing.injOn hz hc (by simp only [h,crossing_spec.2,sub_self])
  · rintro rfl
    exact crossing_spec.2
  · simpa only [crossing_spec.2,sub_self,sub_pos] using r

theorem shared_shorter {z : ℝ} (hz : z ∈ Icc (237/1000 : ℝ) (119/500)) :
    shorter z = if z ≤ crossing then arcPath z else zPath z := by
  have h : arcLength z ≤ totalLength z ↔ z ≤ crossing := by
    simpa only [not_lt] using not_congr (shared_crossing hz).2.2
  simp only [shorter,h]

theorem shared_exclusions {z : ℝ} (hz : z ∈ Icc (237/1000 : ℝ) (119/500)) :
    (z < crossing → value z < totalLength z) ∧
    (crossing < z → value z < arcLength z) := by
  have h := value_le_min (by linarith only [hz.1] : 1/5 ≤ z) hz.2
  exact ⟨fun e => (h.trans (min_le_left _ _)).trans_lt ((shared_crossing hz).1.mpr e),
    fun e => (h.trans (min_le_right _ _)).trans_lt ((shared_crossing hz).2.2.mpr e)⟩

end Bellman.RightPilot.Arc25.Atlas
