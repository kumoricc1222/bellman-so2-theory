import Bellman.SO2.S27.UpperCells.Part0
import Bellman.SO2.S27.UpperCells.Part1
import Bellman.SO2.S27.UpperCells.Part2
import Bellman.SO2.S27.UpperCells.Part3
import Bellman.SO2.S27.UpperCells.Part4
import Bellman.SO2.S27.UpperCells.Part5
import Bellman.SO2.S27.UpperCells.Part6
import Bellman.SO2.S27.UpperCells.Part7
import Bellman.SO2.S27.UpperCells.Part8
import Bellman.SO2.S27.UpperCells.Part9
import Bellman.SO2.S27.UpperCells.Part10
import Bellman.SO2.S27.UpperCells.Part11
import Bellman.SO2.S27.UpperCells.Part12
import Bellman.SO2.S27.UpperCells.Part13
import Bellman.SO2.S27.TransferRows.All

namespace Bellman.SO2.S27

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem upperRows_checked : upperRows.all UpperRow.check = true := by
  have he : upperRows = ((upperRows.drop 0).take 1) ++
      ((upperRows.drop 1).take 1) ++
      ((upperRows.drop 2).take 1) ++
      ((upperRows.drop 3).take 1) ++
      ((upperRows.drop 4).take 1) ++
      ((upperRows.drop 5).take 1) ++
      ((upperRows.drop 6).take 1) ++
      ((upperRows.drop 7).take 1) ++
      ((upperRows.drop 8).take 1) ++
      ((upperRows.drop 9).take 3) ++
      ((upperRows.drop 12).take 3) ++
      ((upperRows.drop 15).take 3) ++
      ((upperRows.drop 18).take 3) ++
      ((upperRows.drop 21).take 2) := rfl
  conv_lhs => rw [he]
  simp only [List.all_append,UpperCells.checked0,UpperCells.checked1,UpperCells.checked2,UpperCells.checked3,UpperCells.checked4,UpperCells.checked5,UpperCells.checked6,UpperCells.checked7,UpperCells.checked8,UpperCells.checked9,UpperCells.checked10,UpperCells.checked11,UpperCells.checked12,UpperCells.checked13,Bool.and_self]

private theorem upperRows_cover : TransferRows.consecutive (1529/5000) (194/625)
    (upperRows.map UpperRow.transfer) = true := by decide +kernel

theorem exists_upperRow (z : Set.Icc (1/4 : ℝ) S28.e27) (h : (1529/5000:ℝ) ≤ z) :
    ∃ r ∈ upperRows, r.transfer.Z.Contains (z:ℝ) ∧ r.check = true := by
  obtain ⟨t,ht,hz⟩ := TransferRows.consecutive_sound (z := (z:ℝ)) upperRows_cover
    (by norm_num; exact h)
    (by norm_num; linarith only [z.2.2,S28.e27_mem_Ioo.2]) (by norm_num)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  exact ⟨r,hr,hz,List.all_eq_true.mp upperRows_checked r hr⟩

end Bellman.SO2.S27
