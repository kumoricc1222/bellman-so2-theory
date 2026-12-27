import Bellman.RightPilot.Arc24.LowSweep.Rows

namespace Bellman.RightPilot.Arc24.LowSweep
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem good4 : row4.Good := by decide +kernel

end Bellman.RightPilot.Arc24.LowSweep
