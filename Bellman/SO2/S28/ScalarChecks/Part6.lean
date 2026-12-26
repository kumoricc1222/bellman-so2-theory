import Bellman.SO2.S28.ScalarChecker

/-! Kernel computations for a consecutive group of S28 parameter tiles. -/

namespace Bellman.SO2.S28

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem scalarRows20_checked : scalarRows20.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows21_checked : scalarRows21.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows22_checked : scalarRows22.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows23_checked : scalarRows23.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

end Bellman.SO2.S28
