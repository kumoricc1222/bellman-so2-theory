import Bellman.SO2.S26.Below30Cells.Part0
import Bellman.SO2.S26.Below30Cells.Part1
import Bellman.SO2.S26.Below30Cells.Part2
import Bellman.SO2.S26.Below30Cells.Part3
import Bellman.SO2.S26.Below30Cells.Part4
import Bellman.SO2.S26.Below30Cells.Part5
import Bellman.SO2.S26.Below30Cells.Part6
import Bellman.SO2.S26.Below30Cells.Part7
import Bellman.SO2.S26.Below30Cells.Part8
import Bellman.SO2.S26.Below30Cells.Part9
import Bellman.SO2.S26.Below30Cells.Part10
import Bellman.SO2.S26.Below30Cells.Part11
import Bellman.SO2.S26.Below30Cells.Part12
import Bellman.SO2.S26.Below30Cells.Part13
import Bellman.SO2.S26.Below30Cells.Part14
import Bellman.SO2.S26.Below30Cells.Part15

/-!
# Exact global SO(2) optimum on `[121/500, 1/4]`

Joins the 160 kernel-verified cells in `Below30Cells.Part0..15` to prove
global optimality of `S26.zPath z` across `121 / 500 ≤ z ≤ 1 / 4`.
-/

namespace Bellman.SO2.S26

open Set
open scoped ENNReal

theorem optimum_eq_below30 {z : ℝ} (hz0 : (121 / 500 : ℝ) ≤ z) (hz1 : z ≤ 1 / 4) :
    optimum z = ENNReal.ofReal (totalLength z) := by
  by_cases hp0 : z ≤ (97/400 : ℝ)
  · exact Below30Cells.Part0.exact_part0 hz0 hp0
  by_cases hp1 : z ≤ (243/1000 : ℝ)
  · exact Below30Cells.Part1.exact_part1 (lt_of_not_ge hp0).le hp1
  by_cases hp2 : z ≤ (487/2000 : ℝ)
  · exact Below30Cells.Part2.exact_part2 (lt_of_not_ge hp1).le hp2
  by_cases hp3 : z ≤ (61/250 : ℝ)
  · exact Below30Cells.Part3.exact_part3 (lt_of_not_ge hp2).le hp3
  by_cases hp4 : z ≤ (489/2000 : ℝ)
  · exact Below30Cells.Part4.exact_part4 (lt_of_not_ge hp3).le hp4
  by_cases hp5 : z ≤ (49/200 : ℝ)
  · exact Below30Cells.Part5.exact_part5 (lt_of_not_ge hp4).le hp5
  by_cases hp6 : z ≤ (491/2000 : ℝ)
  · exact Below30Cells.Part6.exact_part6 (lt_of_not_ge hp5).le hp6
  by_cases hp7 : z ≤ (123/500 : ℝ)
  · exact Below30Cells.Part7.exact_part7 (lt_of_not_ge hp6).le hp7
  by_cases hp8 : z ≤ (493/2000 : ℝ)
  · exact Below30Cells.Part8.exact_part8 (lt_of_not_ge hp7).le hp8
  by_cases hp9 : z ≤ (247/1000 : ℝ)
  · exact Below30Cells.Part9.exact_part9 (lt_of_not_ge hp8).le hp9
  by_cases hp10 : z ≤ (99/400 : ℝ)
  · exact Below30Cells.Part10.exact_part10 (lt_of_not_ge hp9).le hp10
  by_cases hp11 : z ≤ (31/125 : ℝ)
  · exact Below30Cells.Part11.exact_part11 (lt_of_not_ge hp10).le hp11
  by_cases hp12 : z ≤ (497/2000 : ℝ)
  · exact Below30Cells.Part12.exact_part12 (lt_of_not_ge hp11).le hp12
  by_cases hp13 : z ≤ (249/1000 : ℝ)
  · exact Below30Cells.Part13.exact_part13 (lt_of_not_ge hp12).le hp13
  by_cases hp14 : z ≤ (499/2000 : ℝ)
  · exact Below30Cells.Part14.exact_part14 (lt_of_not_ge hp13).le hp14
  · exact Below30Cells.Part15.exact_part15 (lt_of_not_ge hp14).le hz1

theorem zPath_optimal_below30 {z : ℝ} (hz0 : (121 / 500 : ℝ) ≤ z) (hz1 : z ≤ 1 / 4) :
    EscapesAt z (zPath z) ∧ Rectifiable (zPath z) ∧ length (zPath z) = optimum z := by
  have hz0' : (1 / 5 : ℝ) ≤ z := by linarith only [hz0]
  have hzpos : 0 < z := by linarith only [hz0]
  have hzlt : z < 3 / 4 := by linarith only [hz1]
  have he := zPath_escapes hz0' hz1
  have hl := length_zPath hzpos hzlt
  have hr : Rectifiable (zPath z) := by rw [Rectifiable, hl]; exact ENNReal.ofReal_ne_top
  exact ⟨he, hr, hl.trans (optimum_eq_below30 hz0 hz1).symm⟩

end Bellman.SO2.S26
