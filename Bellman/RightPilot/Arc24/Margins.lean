import Bellman.RightPilot.Arc24.Angular

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Angular

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checked : cells.all check = true := by decide +kernel

theorem margins {z : ℝ} (hz : z ∈ Joined.interval) :
    Margins z (Joined.P z) (Joined.Q z) (Joined.B z) (Joined.D z) :=
  sound hz checked

end Bellman.RightPilot.Arc24.Angular
