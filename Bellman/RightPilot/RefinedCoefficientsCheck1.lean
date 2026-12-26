import Bellman.RightPilot.RefinedCoefficientsSpec

namespace Bellman.RightPilot.Refined

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1 : ∀ i : Fin 10, coeffOK ⟨i.val + 10*1, by omega⟩ = true := by
  decide +kernel

end Bellman.RightPilot.Refined
