import Bellman.SO2.S27.MiddleOrderData

namespace Bellman.SO2.S27.MiddleOrderCover
open OrderCover

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checkedPart5 : ((states.toList.drop 400).take 80).all (checkState config states) = true := by decide +kernel

end Bellman.SO2.S27.MiddleOrderCover
