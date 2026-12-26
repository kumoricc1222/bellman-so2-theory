import Bellman.SO2.S27.LowExtension
import Bellman.SO2.S27.UpperInterval
import Bellman.SO2.S27.InteriorCells.Chunk30
import Bellman.SO2.S27.InteriorCells.Chunk40
import Bellman.SO2.S27.InteriorCells.Chunk50
import Bellman.SO2.S27.InteriorCells.Chunk60
import Bellman.SO2.S27.InteriorCells.Chunk70
import Bellman.SO2.S27.InteriorCells.Chunk80
import Bellman.SO2.S27.InteriorCells.Chunk90
import Bellman.SO2.S27.InteriorCells.Chunk100
import Bellman.SO2.S27.InteriorCells.Chunk110
import Bellman.SO2.S27.InteriorCells.Chunk120
import Bellman.SO2.S27.InteriorCells.Chunk130
import Bellman.SO2.S27.InteriorCells.Chunk140
import Bellman.SO2.S27.InteriorCells.Chunk150
import Bellman.SO2.S27.InteriorCells.Chunk160
import Bellman.SO2.S27.InteriorCells.Chunk170
import Bellman.SO2.S27.InteriorCells.Chunk180
import Bellman.SO2.S27.InteriorCells.Chunk190
import Bellman.SO2.S27.InteriorCells.Chunk200
import Bellman.SO2.S27.InteriorCells.Chunk210
import Bellman.SO2.S27.InteriorCells.Chunk220
import Bellman.SO2.S27.InteriorCells.Chunk230
import Bellman.SO2.S27.InteriorCells.Chunk240
import Bellman.SO2.S27.InteriorCells.Chunk250
import Bellman.SO2.S27.InteriorCells.Chunk260
import Bellman.SO2.S27.InteriorCells.Chunk270

namespace Bellman.SO2.S27
open Set BandAssembly InteriorCells
private theorem exactInterior : ExactOn (32/125) (1529/5000) := (join (join (join (join chunk30 (join chunk40 chunk50)) (join chunk60 (join chunk70 chunk80))) (join (join chunk90 (join chunk100 chunk110)) (join chunk120 (join chunk130 chunk140)))) (join (join (join chunk150 (join chunk160 chunk170)) (join chunk180 (join chunk190 chunk200))) (join (join chunk210 (join chunk220 chunk230)) (join (join chunk240 chunk250) (join chunk260 chunk270)))))

/-- The global optimum on the entire closed S27 branch. -/
theorem exact (z : Icc (1/4 : ℝ) S28.e27) :
    optimum z = ENNReal.ofReal (S28.s27Length z (branchAngles z).1 (branchAngles z).2) := by
  by_cases h : (z:ℝ) ≤ 32/125
  · exact exact_low_extended z h
  by_cases k : (1529/5000:ℝ) ≤ z
  · exact exact_upper z k
  apply exactInterior z <;> push_cast
  · exact (lt_of_not_ge h).le
  · exact (lt_of_not_ge k).le

theorem candidate_is_optimal (z : Icc (1/4 : ℝ) S28.e27) :
    optimum z = length (candidate z) := (exact z).trans (length_candidate z).symm

#print axioms exact
end Bellman.SO2.S27
