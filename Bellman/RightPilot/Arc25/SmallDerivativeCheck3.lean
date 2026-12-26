import Bellman.RightPilot.Arc25.SmallDerivativeData

namespace Bellman.RightPilot.Arc25.SmallCritical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem derivChecked3 : DerivOK 3 := by
  unfold DerivOK
  decide +kernel

theorem coeffChecked3 : CoeffOK 3 := by
  unfold CoeffOK
  decide +kernel

end Bellman.RightPilot.Arc25.SmallCritical
