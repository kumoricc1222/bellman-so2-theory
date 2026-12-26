import Bellman.SO2.S28.ScalarChecker

/-! Kernel computations for a consecutive group of S28 parameter tiles. -/

namespace Bellman.SO2.S28

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem scalarRows4_checked : scalarRows4.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows5_checked : scalarRows5.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows6_checked : scalarRows6.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows7_checked : scalarRows7.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

end Bellman.SO2.S28
