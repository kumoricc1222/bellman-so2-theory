import Bellman.SO2.S28.ScalarChecker

/-! Kernel computations for a consecutive group of S28 parameter tiles. -/

namespace Bellman.SO2.S28

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem scalarRows12_checked : scalarRows12.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows13_checked : scalarRows13.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows14_checked : scalarRows14.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows15_checked : scalarRows15.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

end Bellman.SO2.S28
