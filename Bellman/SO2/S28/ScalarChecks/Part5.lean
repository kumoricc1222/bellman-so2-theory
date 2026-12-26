import Bellman.SO2.S28.ScalarChecker

/-! Kernel computations for a consecutive group of S28 parameter tiles. -/

namespace Bellman.SO2.S28

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem scalarRows16_checked : scalarRows16.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows17_checked : scalarRows17.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows18_checked : scalarRows18.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows19_checked : scalarRows19.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

end Bellman.SO2.S28
