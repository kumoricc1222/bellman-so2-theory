import Bellman.SO2.S28.ScalarChecker

/-! Kernel computations for a consecutive group of S28 parameter tiles. -/

namespace Bellman.SO2.S28

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem scalarRows24_checked : scalarRows24.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows25_checked : scalarRows25.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows26_checked : scalarRows26.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows27_checked : scalarRows27.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

end Bellman.SO2.S28
