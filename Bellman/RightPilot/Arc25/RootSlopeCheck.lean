import Bellman.RightPilot.Arc25.RootSlope
import Bellman.RightPilot.Arc25.Roots135

open Bellman.RightPilot.Arc25
namespace Bellman.RightPilot.Arc25.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

theorem slope138 : RootSlope.slopeCheck cell138 pre138 = some true := by decide +kernel
theorem slope139 : RootSlope.slopeCheck cell139 pre139 = some true := by decide +kernel
theorem slope140 : RootSlope.slopeCheck cell140 pre140 = some true := by decide +kernel

end Bellman.RightPilot.Arc25.Atlas
