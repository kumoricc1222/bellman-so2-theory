import Bellman.SO2.S28.ScalarChecker

/-! Kernel computations for a consecutive group of S28 parameter tiles. -/

namespace Bellman.SO2.S28

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem scalarRows0_checked : scalarRows0.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows1_checked : scalarRows1.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows2_checked : scalarRows2.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows3_checked : scalarRows3.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

end Bellman.SO2.S28
