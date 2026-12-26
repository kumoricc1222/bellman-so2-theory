import Bellman.RightPilot.Continue25.SweepRows

namespace Bellman.RightPilot.Continue25

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem good70 : (rows 70).Good := by
  decide +kernel

theorem good71 : (rows 71).Good := by
  decide +kernel

theorem good72 : (rows 72).Good := by
  decide +kernel

theorem good73 : (rows 73).Good := by
  decide +kernel

theorem good74 : (rows 74).Good := by
  decide +kernel

theorem good75 : (rows 75).Good := by
  decide +kernel

theorem good76 : (rows 76).Good := by
  decide +kernel

theorem good77 : (rows 77).Good := by
  decide +kernel

theorem good78 : (rows 78).Good := by
  decide +kernel

theorem good79 : (rows 79).Good := by
  decide +kernel

theorem checked7 (j : Fin 10) : (rows ⟨70 + j.val, by omega⟩).Good := by
  fin_cases j
  · exact good70
  · exact good71
  · exact good72
  · exact good73
  · exact good74
  · exact good75
  · exact good76
  · exact good77
  · exact good78
  · exact good79

end Bellman.RightPilot.Continue25
