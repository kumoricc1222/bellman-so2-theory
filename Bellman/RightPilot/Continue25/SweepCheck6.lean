import Bellman.RightPilot.Continue25.SweepRows

namespace Bellman.RightPilot.Continue25

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem good60 : (rows 60).Good := by
  decide +kernel

theorem good61 : (rows 61).Good := by
  decide +kernel

theorem good62 : (rows 62).Good := by
  decide +kernel

theorem good63 : (rows 63).Good := by
  decide +kernel

theorem good64 : (rows 64).Good := by
  decide +kernel

theorem good65 : (rows 65).Good := by
  decide +kernel

theorem good66 : (rows 66).Good := by
  decide +kernel

theorem good67 : (rows 67).Good := by
  decide +kernel

theorem good68 : (rows 68).Good := by
  decide +kernel

theorem good69 : (rows 69).Good := by
  decide +kernel

theorem checked6 (j : Fin 10) : (rows ⟨60 + j.val, by omega⟩).Good := by
  fin_cases j
  · exact good60
  · exact good61
  · exact good62
  · exact good63
  · exact good64
  · exact good65
  · exact good66
  · exact good67
  · exact good68
  · exact good69

end Bellman.RightPilot.Continue25
