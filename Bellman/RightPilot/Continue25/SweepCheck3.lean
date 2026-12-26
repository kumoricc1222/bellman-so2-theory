import Bellman.RightPilot.Continue25.SweepRows

namespace Bellman.RightPilot.Continue25

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem good30 : (rows 30).Good := by
  decide +kernel

theorem good31 : (rows 31).Good := by
  decide +kernel

theorem good32 : (rows 32).Good := by
  decide +kernel

theorem good33 : (rows 33).Good := by
  decide +kernel

theorem good34 : (rows 34).Good := by
  decide +kernel

theorem good35 : (rows 35).Good := by
  decide +kernel

theorem good36 : (rows 36).Good := by
  decide +kernel

theorem good37 : (rows 37).Good := by
  decide +kernel

theorem good38 : (rows 38).Good := by
  decide +kernel

theorem good39 : (rows 39).Good := by
  decide +kernel

theorem checked3 (j : Fin 10) : (rows ⟨30 + j.val, by omega⟩).Good := by
  fin_cases j
  · exact good30
  · exact good31
  · exact good32
  · exact good33
  · exact good34
  · exact good35
  · exact good36
  · exact good37
  · exact good38
  · exact good39

end Bellman.RightPilot.Continue25
