import Bellman.SO2.S27.ProperNumerics
import Bellman.SO2.S27.TransferRows.Part0

namespace Bellman.SO2.S27

/-- The first 25 transfer cells cover the low parameter range up to 51/200. -/
def properLowRows : List TransferBox := TransferRows.part0.take 25

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked0 :
    ((properLowRows.drop 0).take 5).all (fun r => properZonotopeCheck r false) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked1 :
    ((properLowRows.drop 5).take 5).all (fun r => properZonotopeCheck r false) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked2 :
    ((properLowRows.drop 10).take 5).all (fun r => properZonotopeCheck r false) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked3 :
    ((properLowRows.drop 15).take 5).all (fun r => properZonotopeCheck r false) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem checked4 :
    ((properLowRows.drop 20).take 5).all (fun r => properZonotopeCheck r false) = true := by
  decide +kernel

theorem properLowRows_checked : properLowRows.all (fun r => properZonotopeCheck r false) = true := by
  have h : properLowRows = (properLowRows.drop 0).take 5 ++ (properLowRows.drop 5).take 5 ++
      (properLowRows.drop 10).take 5 ++ (properLowRows.drop 15).take 5 ++
      (properLowRows.drop 20).take 5 := rfl
  conv_lhs => rw [h]
  simp only [List.all_append,checked0,checked1,checked2,checked3,checked4,Bool.and_self]

end Bellman.SO2.S27
