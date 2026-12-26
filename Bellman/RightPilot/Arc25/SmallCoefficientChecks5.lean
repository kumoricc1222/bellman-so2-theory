import Bellman.RightPilot.Arc25.SmallCoefficients

namespace Bellman.RightPilot.Arc25.SmallCoefficients

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked5 : ∀ j : Fin 5, check ⟨j.val + 25, by omega⟩ = true := by
  decide +kernel

end Bellman.RightPilot.Arc25.SmallCoefficients
