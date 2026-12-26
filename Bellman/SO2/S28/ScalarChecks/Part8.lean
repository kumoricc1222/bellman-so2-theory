import Bellman.SO2.S28.ScalarChecker

/-! Kernel computations for a consecutive group of S28 parameter tiles. -/

namespace Bellman.SO2.S28

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem scalarRows28_checked : scalarRows28.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows29_checked : scalarRows29.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows30_checked : scalarRows30.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows31_checked : scalarRows31.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

end Bellman.SO2.S28
