import Bellman.SO2.S27.UpperData

namespace Bellman.SO2.S27.UpperCells

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked6 : ((upperRows.drop 6).take 1).all UpperRow.check = true := by decide +kernel

end Bellman.SO2.S27.UpperCells
