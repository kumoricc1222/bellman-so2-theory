import Bellman.SO2.S28.ProperForceChecks.Part1
import Bellman.SO2.S28.ProperForceChecks.Part2
import Bellman.SO2.S28.ProperForceChecks.Part3
import Bellman.SO2.S28.ProperForceChecks.Part4
import Bellman.SO2.S28.ProperForceChecks.Part5
import Bellman.SO2.S28.ProperForceChecks.Part6
import Bellman.SO2.S28.ProperForceChecks.Part7
import Bellman.SO2.S28.ProperForceChecks.Part8
import Bellman.SO2.S28.ProperForceChecks.Part9
import Bellman.SO2.S28.ProperForceChecks.Part10
import Bellman.SO2.S28.ProperForceChecks.Part11
import Bellman.SO2.S28.ProperForceChecks.Part12

namespace Bellman.SO2.S28

theorem proper_force_checks : properRows.all ProperRow.properForceCheck = true := by
  simp only [properRows,List.all_append,properTailGroup0,properTailGroup1,properTailGroup2,
    properTailGroup3,properTailGroup4,properTailGroup5,properTailGroup6,properTailGroup7,
    properTailGroup8,properTailGroup9,properTailGroup10,properTailGroup11,Bool.and_self]

end Bellman.SO2.S28
