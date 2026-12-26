import Bellman.RightPilot.Continue25.SweepRows

namespace Bellman.RightPilot.Continue25

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem good80 : (rows 80).Good := by
  decide +kernel

theorem good81 : (rows 81).Good := by
  decide +kernel

theorem good82 : (rows 82).Good := by
  decide +kernel

theorem good83 : (rows 83).Good := by
  decide +kernel

theorem good84 : (rows 84).Good := by
  decide +kernel

theorem good85 : (rows 85).Good := by
  decide +kernel

theorem good86 : (rows 86).Good := by
  decide +kernel

theorem good87 : (rows 87).Good := by
  decide +kernel

theorem good88 : (rows 88).Good := by
  decide +kernel

theorem good89 : (rows 89).Good := by
  decide +kernel

theorem checked8 (j : Fin 10) : (rows ⟨80 + j.val, by omega⟩).Good := by
  fin_cases j
  · exact good80
  · exact good81
  · exact good82
  · exact good83
  · exact good84
  · exact good85
  · exact good86
  · exact good87
  · exact good88
  · exact good89

end Bellman.RightPilot.Continue25
