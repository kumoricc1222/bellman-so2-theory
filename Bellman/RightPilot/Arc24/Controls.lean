import Bellman.RightPilot.Arc24.Band

namespace Bellman.RightPilot.Arc24.Band
open Arc25

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

/-- A zero preconditioner cannot certify a root. -/
theorem reject_singular :
    Box.check Equations.residual cell 0 ≠ some true := by decide +kernel

/-- Even though the last interval is a singleton, replacing the last
equation by an identically zero residual violates the contraction check. -/
theorem reject_missing_axis :
    Box.check ![Equations.residual 0,Equations.residual 1,Formula.lit 0] cell
      preconditioner ≠ some true := by decide +kernel

/-- Reversing the two endpoints is rejected explicitly. -/
theorem reject_reversed :
    Box.check Equations.residual {cell with Z := ⟨cell.Z.hi,cell.Z.lo⟩}
      preconditioner ≠ some true := by decide +kernel

end Bellman.RightPilot.Arc24.Band
