import Bellman.SO2.S28.ScalarChecker

/-! Kernel computations for a consecutive group of S28 parameter tiles. -/

namespace Bellman.SO2.S28

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem scalarRows32_checked : scalarRows32.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows33_checked : scalarRows33.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows34_checked : scalarRows34.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

end Bellman.SO2.S28
