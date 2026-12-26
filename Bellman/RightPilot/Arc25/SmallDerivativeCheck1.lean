import Bellman.RightPilot.Arc25.SmallDerivativeData

namespace Bellman.RightPilot.Arc25.SmallCritical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem derivChecked1 : DerivOK 1 := by
  unfold DerivOK
  decide +kernel

theorem coeffChecked1 : CoeffOK 1 := by
  unfold CoeffOK
  decide +kernel

end Bellman.RightPilot.Arc25.SmallCritical
