import Bellman.RightPilot.Arc25.MassPoints
import Bellman.RightPilot.Arc25.SharedReduction

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

/-- The different target ceilings used for groups 6 and 10. At a
subdivision point both adjacent estimates are available. -/
structure PriceCaps (z : ℝ) : Prop where
  uniform : jointMass z ≤ 1049/500
  first : jointMass z ≤ 209781/100000
  second : 47463/200000 ≤ z → jointMass z ≤ 2097531/1000000
  third : 47529/200000 ≤ z → jointMass z ≤ 2097239/1000000
  last : 47597/200000 ≤ z → jointMass z ≤ 104847/50000

def ArcDecreasing : Prop :=
  AntitoneOn (fun z => mass z (Gap.P z) (Gap.r z) (Gap.s z))
    (Icc (237/1000:ℝ) (119/500))

theorem price_caps (h : ArcDecreasing) {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    PriceCaps z := by
  have cost {w : ℝ} (hw : 237/1000 ≤ w) (hwz : w ≤ z) :
      jointMass z ≤ mass w (Gap.P w) (Gap.r w) (Gap.s w) :=
    (min_le_left _ _).trans (h ⟨hw,hwz.trans hi⟩ ⟨lo,hi⟩ hwz)
  have hu := (cost le_rfl lo).trans_lt Atlas.priceCap0
  refine ⟨by linarith only [hu],by linarith only [hu],?_,?_,?_⟩
  · intro hz
    have hm := (cost (by norm_num : (237/1000:ℝ) ≤ 47463/200000) hz).trans_lt Atlas.priceCap32
    linarith only [hm]
  · intro hz
    have hm := (cost (by norm_num : (237/1000:ℝ) ≤ 47529/200000) hz).trans_lt Atlas.priceCap65
    linarith only [hm]
  · intro hz
    have hm := (cost (by norm_num : (237/1000:ℝ) ≤ 47597/200000) hz).trans_lt Atlas.priceCap99
    linarith only [hm]

end
end Bellman.RightPilot.Arc25
