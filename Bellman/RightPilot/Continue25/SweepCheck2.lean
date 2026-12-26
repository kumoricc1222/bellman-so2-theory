import Bellman.RightPilot.Continue25.SweepRows

namespace Bellman.RightPilot.Continue25

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem good20 : (rows 20).Good := by
  decide +kernel

theorem good21 : (rows 21).Good := by
  decide +kernel

theorem good22 : (rows 22).Good := by
  decide +kernel

theorem good23 : (rows 23).Good := by
  decide +kernel

theorem good24 : (rows 24).Good := by
  decide +kernel

theorem good25 : (rows 25).Good := by
  decide +kernel

theorem good26 : (rows 26).Good := by
  decide +kernel

theorem good27 : (rows 27).Good := by
  decide +kernel

theorem good28 : (rows 28).Good := by
  decide +kernel

theorem good29 : (rows 29).Good := by
  decide +kernel

theorem checked2 (j : Fin 10) : (rows ⟨20 + j.val, by omega⟩).Good := by
  fin_cases j
  · exact good20
  · exact good21
  · exact good22
  · exact good23
  · exact good24
  · exact good25
  · exact good26
  · exact good27
  · exact good28
  · exact good29

end Bellman.RightPilot.Continue25
