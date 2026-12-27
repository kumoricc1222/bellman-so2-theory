import Bellman.RightPilot.Arc24.LowSweep.Check0
import Bellman.RightPilot.Arc24.LowSweep.Check1
import Bellman.RightPilot.Arc24.LowSweep.Check2
import Bellman.RightPilot.Arc24.LowSweep.Check3
import Bellman.RightPilot.Arc24.LowSweep.Check4

open Set Bellman.SO2 Bellman.RightPilot.Continue25
namespace Bellman.RightPilot.Arc24.LowSweep

/-- The five closed rectangles cover the full lower slab, including its
left endpoint and all shared angular boundaries. -/
theorem sweep_valid {z σ M : ℝ} (za : 207269/1000000 ≤ z) (zb : z ≤ 21/100)
    (sa : 0 ≤ σ) (sb : σ ≤ 513/1000) (hm : M ≤ 2126747/1000000) :
    ∃ w, ValidFor z σ M w := by
  have hz0 : row0.Z.Contains z := by
    norm_num [row0, RationalInterval.Contains]
    exact ⟨za,zb⟩
  have hz1 : row1.Z.Contains z := by
    norm_num [row1, RationalInterval.Contains]
    exact ⟨za,zb⟩
  have hz2 : row2.Z.Contains z := by
    norm_num [row2, RationalInterval.Contains]
    exact ⟨za,zb⟩
  have hz3 : row3.Z.Contains z := by
    norm_num [row3, RationalInterval.Contains]
    exact ⟨za,zb⟩
  have hz4 : row4.Z.Contains z := by
    norm_num [row4, RationalInterval.Contains]
    exact ⟨za,zb⟩
  have hm0 : M ≤ (row0.target : ℝ) := by
    norm_num [row0]
    exact hm
  have hm1 : M ≤ (row1.target : ℝ) := by
    norm_num [row1]
    exact hm
  have hm2 : M ≤ (row2.target : ℝ) := by
    norm_num [row2]
    exact hm
  have hm3 : M ≤ (row3.target : ℝ) := by
    norm_num [row3]
    exact hm
  have hm4 : M ≤ (row4.target : ℝ) := by
    norm_num [row4]
    exact hm
  by_cases h0 : σ ≤ 513/8000
  · refine ⟨_, row0.sound good0 hz0 ?_ hm0⟩
    norm_num [row0, RationalInterval.Contains]
    exact ⟨sa,h0⟩
  by_cases h1 : σ ≤ 513/4000
  · refine ⟨_, row1.sound good1 hz1 ?_ hm1⟩
    norm_num [row1, RationalInterval.Contains]
    exact ⟨le_of_lt (lt_of_not_ge h0),h1⟩
  by_cases h2 : σ ≤ 513/2000
  · refine ⟨_, row2.sound good2 hz2 ?_ hm2⟩
    norm_num [row2, RationalInterval.Contains]
    exact ⟨le_of_lt (lt_of_not_ge h1),h2⟩
  by_cases h3 : σ ≤ 1539/4000
  · refine ⟨_, row3.sound good3 hz3 ?_ hm3⟩
    norm_num [row3, RationalInterval.Contains]
    exact ⟨le_of_lt (lt_of_not_ge h2),h3⟩
  refine ⟨_, row4.sound good4 hz4 ?_ hm4⟩
  norm_num [row4, RationalInterval.Contains]
  exact ⟨le_of_lt (lt_of_not_ge h3),sb⟩

end Bellman.RightPilot.Arc24.LowSweep


