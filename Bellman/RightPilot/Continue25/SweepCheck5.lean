import Bellman.RightPilot.Continue25.SweepRows

namespace Bellman.RightPilot.Continue25

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem good50 : (rows 50).Good := by
  decide +kernel

theorem good51 : (rows 51).Good := by
  decide +kernel

theorem good52 : (rows 52).Good := by
  decide +kernel

theorem good53 : (rows 53).Good := by
  decide +kernel

theorem good54 : (rows 54).Good := by
  decide +kernel

theorem good55 : (rows 55).Good := by
  decide +kernel

theorem good56 : (rows 56).Good := by
  decide +kernel

theorem good57 : (rows 57).Good := by
  decide +kernel

theorem good58 : (rows 58).Good := by
  decide +kernel

theorem good59 : (rows 59).Good := by
  decide +kernel

theorem checked5 (j : Fin 10) : (rows ⟨50 + j.val, by omega⟩).Good := by
  fin_cases j
  · exact good50
  · exact good51
  · exact good52
  · exact good53
  · exact good54
  · exact good55
  · exact good56
  · exact good57
  · exact good58
  · exact good59

end Bellman.RightPilot.Continue25
