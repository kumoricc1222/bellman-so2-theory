import Bellman.SO2.S28.ScalarChecker

/-! Kernel computations for a consecutive group of S28 parameter tiles. -/

namespace Bellman.SO2.S28

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem scalarRows8_checked : scalarRows8.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows9_checked : scalarRows9.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows10_checked : scalarRows10.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

theorem scalarRows11_checked : scalarRows11.all ScalarRow.check = true := by
  with_unfolding_all exact Eq.refl true

end Bellman.SO2.S28
