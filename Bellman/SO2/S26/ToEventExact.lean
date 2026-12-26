import Bellman.SO2.S26.ToEventCells.Part0
import Bellman.SO2.S26.ToEventCells.Part1
import Bellman.SO2.S26.ToEventCells.Part2
import Bellman.SO2.S26.Below30Exact

/-!
# Exact global SO(2) optimum on `[zEvent, 1/4]`

Joins the 30 kernel-verified cells in `ToEventCells.Part0..2` on `[zEvent, 121/500]`
with `Below30Exact.optimum_eq_below30` on `[121/500, 1/4]`.
-/

namespace Bellman.SO2.S26

open Set
open scoped ENNReal

theorem optimum_eq_to_event {z : ℝ} (hz0 : zEvent ≤ z) (hz1 : z ≤ (121 / 500 : ℝ)) :
    optimum z = ENNReal.ofReal (totalLength z) := by
  by_cases hp0 : z ≤ (12050146212601/50000000000000 : ℝ)
  · exact ToEventCells.Part0.exact_part0 hz0 hp0
  by_cases hp1 : z ≤ (12075146212601/50000000000000 : ℝ)
  · exact ToEventCells.Part1.exact_part1 (lt_of_not_ge hp0).le hp1
  · exact ToEventCells.Part2.exact_part2 (lt_of_not_ge hp1).le hz1

theorem optimum_eq_above_event {z : ℝ} (hz0 : zEvent ≤ z) (hz1 : z ≤ 1 / 4) :
    optimum z = ENNReal.ofReal (totalLength z) := by
  by_cases hc : z ≤ (121 / 500 : ℝ)
  · exact optimum_eq_to_event hz0 hc
  · exact optimum_eq_below30 (lt_of_not_ge hc).le hz1

end Bellman.SO2.S26
