import Bellman.SO2.S27.LowOrderCover
import Bellman.SO2.S27.GateLowChecks.Parent1
import Bellman.SO2.S27.GateLowChecks.Parent2
import Bellman.SO2.S27.GateLowChecks.Parent3
import Bellman.SO2.S27.GateLowChecks.Parent4
import Bellman.SO2.S27.GateLowChecks.Parent5
import Bellman.SO2.S27.GateLowChecks.Parent6
import Bellman.SO2.S27.GateLowChecks.Parent7
import Bellman.SO2.S27.GateLowChecks.Parent8
import Bellman.SO2.S27.GateLowChecks.Parent9
import Bellman.SO2.S27.GateLowChecks.Parent10
import Bellman.SO2.S27.GateLowChecks.Parent11
import Bellman.SO2.S27.GateLowChecks.Parent12
import Bellman.SO2.S27.GateLowChecks.Parent13
import Bellman.SO2.S27.GateLowChecks.Parent14
import Bellman.SO2.S27.GateLowChecks.Parent15
import Bellman.SO2.S27.GateLowChecks.Parent16
import Bellman.SO2.S27.GateLowChecks.Parent17
import Bellman.SO2.S27.GateLowChecks.Parent18
import Bellman.SO2.S27.GateLowChecks.Parent19
import Bellman.SO2.S27.GateLowChecks.Parent20
import Bellman.SO2.S27.GateLowChecks.Parent21
import Bellman.SO2.S27.GateLowChecks.Parent22
import Bellman.SO2.S27.GateLowChecks.Parent23
import Bellman.SO2.S27.GateLowChecks.Parent24

namespace Bellman.SO2.S27.LowGateRows
open Set FiniteGateFirstCell

/-- A checked row with the projected alphabet and mask lists used by the order table. -/
structure Row where
  data : GateRow
  gates : List Gate
  valid : data.check gates = true
  mask_alphabet : gates.length = 10 ∧ gates.zipIdx.all (fun (g,i) =>
    g.alphabetCheck (alphabet i) && decide (g.masks = LowOrderCover.groupMasks i)) = true
  cap : gates.all (fun g => decide (g.mass < 20/9)) = true

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem exists_row (z : Icc (1/4 : ℝ) S28.e27) (hz : (z:ℝ) ≤ 51/200) :
    ∃ r : Row, r.data.Z.Contains (z:ℝ) := by
  by_cases h0 : (z:ℝ) ≤ 5001/20000
  · refine ⟨⟨FiniteGateFirstCell.row0,FiniteGateFirstCell.gates0,FiniteGateFirstCell.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (1/4 : ℝ) ≤ z ∧ (z:ℝ) ≤ 5001/20000 := by
      exact ⟨z.2.1,h0⟩
    simpa only [FiniteGateFirstCell.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h1 : (z:ℝ) ≤ 2501/10000
  · refine ⟨⟨FiniteGateFirstCell.row1,FiniteGateFirstCell.gates1,FiniteGateFirstCell.checked1,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (5001/20000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 2501/10000 := by
      exact ⟨(lt_of_not_ge h0).le,h1⟩
    simpa only [FiniteGateFirstCell.row1,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h2 : (z:ℝ) ≤ 5003/20000
  · refine ⟨⟨FiniteGateFirstCell.row2,FiniteGateFirstCell.gates2,FiniteGateFirstCell.checked2,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (2501/10000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 5003/20000 := by
      exact ⟨(lt_of_not_ge h1).le,h2⟩
    simpa only [FiniteGateFirstCell.row2,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h3 : (z:ℝ) ≤ 1251/5000
  · refine ⟨⟨FiniteGateFirstCell.row3,FiniteGateFirstCell.gates3,FiniteGateFirstCell.checked3,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (5003/20000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 1251/5000 := by
      exact ⟨(lt_of_not_ge h2).le,h3⟩
    simpa only [FiniteGateFirstCell.row3,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h4 : (z:ℝ) ≤ 313/1250
  · refine ⟨⟨GateLowChecks.Parent1.row0,GateLowChecks.Parent1.gates0,GateLowChecks.Parent1.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (1251/5000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 313/1250 := by
      exact ⟨(lt_of_not_ge h3).le,h4⟩
    simpa only [GateLowChecks.Parent1.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h5 : (z:ℝ) ≤ 1253/5000
  · refine ⟨⟨GateLowChecks.Parent2.row0,GateLowChecks.Parent2.gates0,GateLowChecks.Parent2.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (313/1250 : ℝ) ≤ z ∧ (z:ℝ) ≤ 1253/5000 := by
      exact ⟨(lt_of_not_ge h4).le,h5⟩
    simpa only [GateLowChecks.Parent2.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h6 : (z:ℝ) ≤ 627/2500
  · refine ⟨⟨GateLowChecks.Parent3.row0,GateLowChecks.Parent3.gates0,GateLowChecks.Parent3.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (1253/5000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 627/2500 := by
      exact ⟨(lt_of_not_ge h5).le,h6⟩
    simpa only [GateLowChecks.Parent3.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h7 : (z:ℝ) ≤ 251/1000
  · refine ⟨⟨GateLowChecks.Parent4.row0,GateLowChecks.Parent4.gates0,GateLowChecks.Parent4.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (627/2500 : ℝ) ≤ z ∧ (z:ℝ) ≤ 251/1000 := by
      exact ⟨(lt_of_not_ge h6).le,h7⟩
    simpa only [GateLowChecks.Parent4.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h8 : (z:ℝ) ≤ 157/625
  · refine ⟨⟨GateLowChecks.Parent5.row0,GateLowChecks.Parent5.gates0,GateLowChecks.Parent5.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (251/1000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 157/625 := by
      exact ⟨(lt_of_not_ge h7).le,h8⟩
    simpa only [GateLowChecks.Parent5.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h9 : (z:ℝ) ≤ 1257/5000
  · refine ⟨⟨GateLowChecks.Parent6.row0,GateLowChecks.Parent6.gates0,GateLowChecks.Parent6.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (157/625 : ℝ) ≤ z ∧ (z:ℝ) ≤ 1257/5000 := by
      exact ⟨(lt_of_not_ge h8).le,h9⟩
    simpa only [GateLowChecks.Parent6.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h10 : (z:ℝ) ≤ 629/2500
  · refine ⟨⟨GateLowChecks.Parent7.row0,GateLowChecks.Parent7.gates0,GateLowChecks.Parent7.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (1257/5000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 629/2500 := by
      exact ⟨(lt_of_not_ge h9).le,h10⟩
    simpa only [GateLowChecks.Parent7.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h11 : (z:ℝ) ≤ 1259/5000
  · refine ⟨⟨GateLowChecks.Parent8.row0,GateLowChecks.Parent8.gates0,GateLowChecks.Parent8.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (629/2500 : ℝ) ≤ z ∧ (z:ℝ) ≤ 1259/5000 := by
      exact ⟨(lt_of_not_ge h10).le,h11⟩
    simpa only [GateLowChecks.Parent8.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h12 : (z:ℝ) ≤ 63/250
  · refine ⟨⟨GateLowChecks.Parent9.row0,GateLowChecks.Parent9.gates0,GateLowChecks.Parent9.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (1259/5000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 63/250 := by
      exact ⟨(lt_of_not_ge h11).le,h12⟩
    simpa only [GateLowChecks.Parent9.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h13 : (z:ℝ) ≤ 1261/5000
  · refine ⟨⟨GateLowChecks.Parent10.row0,GateLowChecks.Parent10.gates0,GateLowChecks.Parent10.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (63/250 : ℝ) ≤ z ∧ (z:ℝ) ≤ 1261/5000 := by
      exact ⟨(lt_of_not_ge h12).le,h13⟩
    simpa only [GateLowChecks.Parent10.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h14 : (z:ℝ) ≤ 631/2500
  · refine ⟨⟨GateLowChecks.Parent11.row0,GateLowChecks.Parent11.gates0,GateLowChecks.Parent11.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (1261/5000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 631/2500 := by
      exact ⟨(lt_of_not_ge h13).le,h14⟩
    simpa only [GateLowChecks.Parent11.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h15 : (z:ℝ) ≤ 1263/5000
  · refine ⟨⟨GateLowChecks.Parent12.row0,GateLowChecks.Parent12.gates0,GateLowChecks.Parent12.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (631/2500 : ℝ) ≤ z ∧ (z:ℝ) ≤ 1263/5000 := by
      exact ⟨(lt_of_not_ge h14).le,h15⟩
    simpa only [GateLowChecks.Parent12.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h16 : (z:ℝ) ≤ 158/625
  · refine ⟨⟨GateLowChecks.Parent13.row0,GateLowChecks.Parent13.gates0,GateLowChecks.Parent13.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (1263/5000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 158/625 := by
      exact ⟨(lt_of_not_ge h15).le,h16⟩
    simpa only [GateLowChecks.Parent13.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h17 : (z:ℝ) ≤ 253/1000
  · refine ⟨⟨GateLowChecks.Parent14.row0,GateLowChecks.Parent14.gates0,GateLowChecks.Parent14.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (158/625 : ℝ) ≤ z ∧ (z:ℝ) ≤ 253/1000 := by
      exact ⟨(lt_of_not_ge h16).le,h17⟩
    simpa only [GateLowChecks.Parent14.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h18 : (z:ℝ) ≤ 2531/10000
  · refine ⟨⟨GateLowChecks.Parent15.row0,GateLowChecks.Parent15.gates0,GateLowChecks.Parent15.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (253/1000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 2531/10000 := by
      exact ⟨(lt_of_not_ge h17).le,h18⟩
    simpa only [GateLowChecks.Parent15.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h19 : (z:ℝ) ≤ 633/2500
  · refine ⟨⟨GateLowChecks.Parent15.row1,GateLowChecks.Parent15.gates1,GateLowChecks.Parent15.checked1,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (2531/10000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 633/2500 := by
      exact ⟨(lt_of_not_ge h18).le,h19⟩
    simpa only [GateLowChecks.Parent15.row1,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h20 : (z:ℝ) ≤ 2533/10000
  · refine ⟨⟨GateLowChecks.Parent16.row0,GateLowChecks.Parent16.gates0,GateLowChecks.Parent16.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (633/2500 : ℝ) ≤ z ∧ (z:ℝ) ≤ 2533/10000 := by
      exact ⟨(lt_of_not_ge h19).le,h20⟩
    simpa only [GateLowChecks.Parent16.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h21 : (z:ℝ) ≤ 1267/5000
  · refine ⟨⟨GateLowChecks.Parent16.row1,GateLowChecks.Parent16.gates1,GateLowChecks.Parent16.checked1,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (2533/10000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 1267/5000 := by
      exact ⟨(lt_of_not_ge h20).le,h21⟩
    simpa only [GateLowChecks.Parent16.row1,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h22 : (z:ℝ) ≤ 507/2000
  · refine ⟨⟨GateLowChecks.Parent17.row0,GateLowChecks.Parent17.gates0,GateLowChecks.Parent17.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (1267/5000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 507/2000 := by
      exact ⟨(lt_of_not_ge h21).le,h22⟩
    simpa only [GateLowChecks.Parent17.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h23 : (z:ℝ) ≤ 317/1250
  · refine ⟨⟨GateLowChecks.Parent17.row1,GateLowChecks.Parent17.gates1,GateLowChecks.Parent17.checked1,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (507/2000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 317/1250 := by
      exact ⟨(lt_of_not_ge h22).le,h23⟩
    simpa only [GateLowChecks.Parent17.row1,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h24 : (z:ℝ) ≤ 2537/10000
  · refine ⟨⟨GateLowChecks.Parent18.row0,GateLowChecks.Parent18.gates0,GateLowChecks.Parent18.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (317/1250 : ℝ) ≤ z ∧ (z:ℝ) ≤ 2537/10000 := by
      exact ⟨(lt_of_not_ge h23).le,h24⟩
    simpa only [GateLowChecks.Parent18.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h25 : (z:ℝ) ≤ 1269/5000
  · refine ⟨⟨GateLowChecks.Parent18.row1,GateLowChecks.Parent18.gates1,GateLowChecks.Parent18.checked1,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (2537/10000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 1269/5000 := by
      exact ⟨(lt_of_not_ge h24).le,h25⟩
    simpa only [GateLowChecks.Parent18.row1,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h26 : (z:ℝ) ≤ 2539/10000
  · refine ⟨⟨GateLowChecks.Parent19.row0,GateLowChecks.Parent19.gates0,GateLowChecks.Parent19.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (1269/5000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 2539/10000 := by
      exact ⟨(lt_of_not_ge h25).le,h26⟩
    simpa only [GateLowChecks.Parent19.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h27 : (z:ℝ) ≤ 127/500
  · refine ⟨⟨GateLowChecks.Parent19.row1,GateLowChecks.Parent19.gates1,GateLowChecks.Parent19.checked1,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (2539/10000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 127/500 := by
      exact ⟨(lt_of_not_ge h26).le,h27⟩
    simpa only [GateLowChecks.Parent19.row1,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h28 : (z:ℝ) ≤ 2541/10000
  · refine ⟨⟨GateLowChecks.Parent20.row0,GateLowChecks.Parent20.gates0,GateLowChecks.Parent20.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (127/500 : ℝ) ≤ z ∧ (z:ℝ) ≤ 2541/10000 := by
      exact ⟨(lt_of_not_ge h27).le,h28⟩
    simpa only [GateLowChecks.Parent20.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h29 : (z:ℝ) ≤ 1271/5000
  · refine ⟨⟨GateLowChecks.Parent20.row1,GateLowChecks.Parent20.gates1,GateLowChecks.Parent20.checked1,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (2541/10000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 1271/5000 := by
      exact ⟨(lt_of_not_ge h28).le,h29⟩
    simpa only [GateLowChecks.Parent20.row1,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h30 : (z:ℝ) ≤ 2543/10000
  · refine ⟨⟨GateLowChecks.Parent21.row0,GateLowChecks.Parent21.gates0,GateLowChecks.Parent21.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (1271/5000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 2543/10000 := by
      exact ⟨(lt_of_not_ge h29).le,h30⟩
    simpa only [GateLowChecks.Parent21.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h31 : (z:ℝ) ≤ 159/625
  · refine ⟨⟨GateLowChecks.Parent21.row1,GateLowChecks.Parent21.gates1,GateLowChecks.Parent21.checked1,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (2543/10000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 159/625 := by
      exact ⟨(lt_of_not_ge h30).le,h31⟩
    simpa only [GateLowChecks.Parent21.row1,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h32 : (z:ℝ) ≤ 509/2000
  · refine ⟨⟨GateLowChecks.Parent22.row0,GateLowChecks.Parent22.gates0,GateLowChecks.Parent22.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (159/625 : ℝ) ≤ z ∧ (z:ℝ) ≤ 509/2000 := by
      exact ⟨(lt_of_not_ge h31).le,h32⟩
    simpa only [GateLowChecks.Parent22.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h33 : (z:ℝ) ≤ 1273/5000
  · refine ⟨⟨GateLowChecks.Parent22.row1,GateLowChecks.Parent22.gates1,GateLowChecks.Parent22.checked1,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (509/2000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 1273/5000 := by
      exact ⟨(lt_of_not_ge h32).le,h33⟩
    simpa only [GateLowChecks.Parent22.row1,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h34 : (z:ℝ) ≤ 2547/10000
  · refine ⟨⟨GateLowChecks.Parent23.row0,GateLowChecks.Parent23.gates0,GateLowChecks.Parent23.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (1273/5000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 2547/10000 := by
      exact ⟨(lt_of_not_ge h33).le,h34⟩
    simpa only [GateLowChecks.Parent23.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h35 : (z:ℝ) ≤ 637/2500
  · refine ⟨⟨GateLowChecks.Parent23.row1,GateLowChecks.Parent23.gates1,GateLowChecks.Parent23.checked1,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (2547/10000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 637/2500 := by
      exact ⟨(lt_of_not_ge h34).le,h35⟩
    simpa only [GateLowChecks.Parent23.row1,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  by_cases h36 : (z:ℝ) ≤ 2549/10000
  · refine ⟨⟨GateLowChecks.Parent24.row0,GateLowChecks.Parent24.gates0,GateLowChecks.Parent24.checked0,by decide +kernel,by decide +kernel⟩,?_⟩
    have hInterval : (637/2500 : ℝ) ≤ z ∧ (z:ℝ) ≤ 2549/10000 := by
      exact ⟨(lt_of_not_ge h35).le,h36⟩
    simpa only [GateLowChecks.Parent24.row0,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval
  refine ⟨⟨GateLowChecks.Parent24.row1,GateLowChecks.Parent24.gates1,GateLowChecks.Parent24.checked1,by decide +kernel,by decide +kernel⟩,?_⟩
  have hInterval : (2549/10000 : ℝ) ≤ z ∧ (z:ℝ) ≤ 51/200 := by
    exact ⟨(lt_of_not_ge h36).le,hz⟩
  simpa only [GateLowChecks.Parent24.row1,RationalInterval.Contains,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hInterval

end Bellman.SO2.S27.LowGateRows
