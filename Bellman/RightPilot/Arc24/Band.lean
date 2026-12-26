import Bellman.RightPilot.Arc24.Checker

open Bellman.SO2
namespace Bellman.RightPilot.Arc24.Band
open Arc25

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

def cell : Cell :=
  ⟨⟨21000000000000,21337500000000⟩, ⟨29600000000000,31450000000000⟩,
    ⟨15800000000000,16800000000000⟩, ⟨0,0⟩⟩

def preconditioner : Cell.Preconditioner :=
  !![2490113061/1000000000, -9254161/15625000, 0;
     171217709/500000000, 559685893/1000000000, 0;
     0, 0, 1]

theorem checked : Box.check Equations.residual cell preconditioner = some true := by
  decide +kernel

end Bellman.RightPilot.Arc24.Band
