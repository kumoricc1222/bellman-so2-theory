import Bellman.SO2.S27.LowExact
import Bellman.SO2.S27.LowExtensionFirst
import Bellman.SO2.S27.LowExtensionChecks.Part1
import Bellman.SO2.S27.LowExtensionChecks.Part2
import Bellman.SO2.S27.LowExtensionChecks.Part3
import Bellman.SO2.S27.LowExtensionChecks.Part4
import Bellman.SO2.S27.LowExtensionChecks.Part5
import Bellman.SO2.S27.LowExtensionChecks.Part6
import Bellman.SO2.S27.LowExtensionChecks.Part7
import Bellman.SO2.S27.LowExtensionChecks.Part8
import Bellman.SO2.S27.LowExtensionChecks.Part9

namespace Bellman.SO2.S27
open Set FiniteGateFirstCell LowExtensionChecks

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem exists_extraGateRow (z : ℝ) (hlo : (51/200:ℝ) ≤ z) (hhi : z ≤ 32/125) :
    ∃ r : LowGateRows.Row, r.data.Z.Contains z := by
  by_cases h0 : z ≤ 2551/10000
  · refine ⟨LowExtensionFirst.cert0,?_⟩
    change ((51/200 : ℚ) : ℝ) ≤ z ∧ z ≤ ((2551/10000 : ℚ) : ℝ)
    push_cast
    exact ⟨hlo,h0⟩
  by_cases h1 : z ≤ 319/1250
  · refine ⟨cert1,?_⟩
    change ((2551/10000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((319/1250 : ℚ) : ℝ)
    push_cast
    exact ⟨(lt_of_not_ge h0).le,h1⟩
  by_cases h2 : z ≤ 2553/10000
  · refine ⟨cert2,?_⟩
    change ((319/1250 : ℚ) : ℝ) ≤ z ∧ z ≤ ((2553/10000 : ℚ) : ℝ)
    push_cast
    exact ⟨(lt_of_not_ge h1).le,h2⟩
  by_cases h3 : z ≤ 1277/5000
  · refine ⟨cert3,?_⟩
    change ((2553/10000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1277/5000 : ℚ) : ℝ)
    push_cast
    exact ⟨(lt_of_not_ge h2).le,h3⟩
  by_cases h4 : z ≤ 511/2000
  · refine ⟨cert4,?_⟩
    change ((1277/5000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((511/2000 : ℚ) : ℝ)
    push_cast
    exact ⟨(lt_of_not_ge h3).le,h4⟩
  by_cases h5 : z ≤ 639/2500
  · refine ⟨cert5,?_⟩
    change ((511/2000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((639/2500 : ℚ) : ℝ)
    push_cast
    exact ⟨(lt_of_not_ge h4).le,h5⟩
  by_cases h6 : z ≤ 2557/10000
  · refine ⟨cert6,?_⟩
    change ((639/2500 : ℚ) : ℝ) ≤ z ∧ z ≤ ((2557/10000 : ℚ) : ℝ)
    push_cast
    exact ⟨(lt_of_not_ge h5).le,h6⟩
  by_cases h7 : z ≤ 1279/5000
  · refine ⟨cert7,?_⟩
    change ((2557/10000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((1279/5000 : ℚ) : ℝ)
    push_cast
    exact ⟨(lt_of_not_ge h6).le,h7⟩
  by_cases h8 : z ≤ 2559/10000
  · refine ⟨cert8,?_⟩
    change ((1279/5000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((2559/10000 : ℚ) : ℝ)
    push_cast
    exact ⟨(lt_of_not_ge h7).le,h8⟩
  refine ⟨cert9,?_⟩
  change ((2559/10000 : ℚ) : ℝ) ≤ z ∧ z ≤ ((32/125 : ℚ) : ℝ)
  push_cast
  exact ⟨(lt_of_not_ge h8).le,hhi⟩

private def extraTransferRows := (TransferRows.part0.drop 25).take 5

private theorem extraTransferRows_checked :
    extraTransferRows.all (fun r => properZonotopeCheck r false) = true := by decide +kernel

private theorem extraTransferRows_cover :
    TransferRows.consecutive (51/200) (32/125) extraTransferRows = true := by decide +kernel

/-- Exact global escape length through the initial extension of the low S27 band. -/
theorem exact_low_extended (z : Icc (1/4 : ℝ) S28.e27) (hz : (z:ℝ) ≤ 32/125) :
    optimum z = ENNReal.ofReal (S28.s27Length z (branchAngles z).1 (branchAngles z).2) := by
  by_cases hlow : (z:ℝ) ≤ 51/200
  · exact exact_low z hlow
  have hleft : (1/4:ℝ) < z := by linarith only [lt_of_not_ge hlow]
  obtain ⟨a,ha⟩ := exists_extraGateRow z (lt_of_not_ge hlow).le hz
  obtain ⟨r,hr,hzr⟩ := TransferRows.consecutive_sound extraTransferRows_cover
    (by norm_num; exact (lt_of_not_ge hlow).le) (by norm_num; exact hz) (by norm_num)
  have ht := List.all_eq_true.mp TransferRows.part0_verified r (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  have hp := List.all_eq_true.mp extraTransferRows_checked r hr
  rw [← length_candidate]
  exact exact_of_low_rows z hleft (hz.trans (by norm_num)) a ha
    (low_continuous_of_outer z hleft
      (orderedOuterBound_of_proper z (orderedProperBound_of_checked_row z hleft hzr ht hp)))

end Bellman.SO2.S27
