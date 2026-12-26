import Bellman.SO2.S27.UpperData

namespace Bellman.SO2.S27.UpperCells

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked13 : ((upperRows.drop 21).take 2).all UpperRow.check = true := by decide +kernel

end Bellman.SO2.S27.UpperCells
