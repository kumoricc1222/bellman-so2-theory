import Bellman.RightPilot.Continue25.SweepRows

namespace Bellman.RightPilot.Continue25

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem good40 : (rows 40).Good := by
  decide +kernel

theorem good41 : (rows 41).Good := by
  decide +kernel

theorem good42 : (rows 42).Good := by
  decide +kernel

theorem good43 : (rows 43).Good := by
  decide +kernel

theorem good44 : (rows 44).Good := by
  decide +kernel

theorem good45 : (rows 45).Good := by
  decide +kernel

theorem good46 : (rows 46).Good := by
  decide +kernel

theorem good47 : (rows 47).Good := by
  decide +kernel

theorem good48 : (rows 48).Good := by
  decide +kernel

theorem good49 : (rows 49).Good := by
  decide +kernel

theorem checked4 (j : Fin 10) : (rows ⟨40 + j.val, by omega⟩).Good := by
  fin_cases j
  · exact good40
  · exact good41
  · exact good42
  · exact good43
  · exact good44
  · exact good45
  · exact good46
  · exact good47
  · exact good48
  · exact good49

end Bellman.RightPilot.Continue25
