import Bellman.RightPilot.Continue25.SweepRows

namespace Bellman.RightPilot.Continue25

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem good10 : (rows 10).Good := by
  decide +kernel

theorem good11 : (rows 11).Good := by
  decide +kernel

theorem good12 : (rows 12).Good := by
  decide +kernel

theorem good13 : (rows 13).Good := by
  decide +kernel

theorem good14 : (rows 14).Good := by
  decide +kernel

theorem good15 : (rows 15).Good := by
  decide +kernel

theorem good16 : (rows 16).Good := by
  decide +kernel

theorem good17 : (rows 17).Good := by
  decide +kernel

theorem good18 : (rows 18).Good := by
  decide +kernel

theorem good19 : (rows 19).Good := by
  decide +kernel

theorem checked1 (j : Fin 10) : (rows ⟨10 + j.val, by omega⟩).Good := by
  fin_cases j
  · exact good10
  · exact good11
  · exact good12
  · exact good13
  · exact good14
  · exact good15
  · exact good16
  · exact good17
  · exact good18
  · exact good19

end Bellman.RightPilot.Continue25
