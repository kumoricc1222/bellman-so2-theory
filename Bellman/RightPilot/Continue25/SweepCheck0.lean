import Bellman.RightPilot.Continue25.SweepRows

namespace Bellman.RightPilot.Continue25

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem good0 : (rows 0).Good := by
  decide +kernel

theorem good1 : (rows 1).Good := by
  decide +kernel

theorem good2 : (rows 2).Good := by
  decide +kernel

theorem good3 : (rows 3).Good := by
  decide +kernel

theorem good4 : (rows 4).Good := by
  decide +kernel

theorem good5 : (rows 5).Good := by
  decide +kernel

theorem good6 : (rows 6).Good := by
  decide +kernel

theorem good7 : (rows 7).Good := by
  decide +kernel

theorem good8 : (rows 8).Good := by
  decide +kernel

theorem good9 : (rows 9).Good := by
  decide +kernel

theorem checked0 (j : Fin 10) : (rows ⟨0 + j.val, by omega⟩).Good := by
  fin_cases j
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9

end Bellman.RightPilot.Continue25
