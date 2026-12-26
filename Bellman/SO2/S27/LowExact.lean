import Bellman.SO2.S27.OuterCuts
import Bellman.SO2.S27.ProperRowSound
import Bellman.SO2.S27.ProperLowCover

namespace Bellman.SO2.S27
open Set

theorem orderedProperBound_of_checked_row (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4:ℝ) < z) {r : TransferBox} (hz : r.Z.Contains (z:ℝ))
    (htransfer : r.check = true) (hchecked : properZonotopeCheck r false = true) :
    OrderedProperBound z := by
  obtain ⟨boxes,hp,hq,hboxes,hmid,hi,ht⟩ := r.properRow_sound_with z hz htransfer 8 false hchecked
  obtain ⟨k₀,hk₀⟩ := eventually_fine_mesh (entryAngle z (branchAngles z).1) (branchAngles z).2 r.properBins.count
  refine ⟨k₀,?_⟩
  intro k hk v arc h n hn cut hcut
  exact boxed_proper_cut_le z (show 0 < (8:ℕ) by decide) hleft hp hq hboxes hmid false hi ht v arc hn h.toMeshCoreWindows cut hcut
    (fun _ hp => corner_before_terminal_proper h hp) (hk₀ k hk)

/-- Exact global escape length on the first closed subinterval of S27. -/
theorem exact_low (z : Icc (1/4 : ℝ) S28.e27) (hz : (z:ℝ) ≤ 51/200) :
    optimum z = ENNReal.ofReal (S28.s27Length z (branchAngles z).1 (branchAngles z).2) := by
  rw [← length_candidate]
  apply low_closed_exact_of_proper z hz
  intro hleft
  obtain ⟨r,_,hr,htransfer,hproper⟩ := exists_properLowRow z hz
  exact orderedProperBound_of_checked_row z hleft hr htransfer hproper

end Bellman.SO2.S27
