import Bellman.SO2.S26.WeightEvent

open Set Bellman.SO2 Bellman.SO2.S26
open Bellman.SO2.RationalInterval (Expression)
open Bellman.SO2.RationalInterval.Expression

namespace Bellman.RightPilot

private theorem mass_value (z : ℝ) : massExpr.value z (yRoot z) = s26Mass z := by
  have a : S27.aExpr.value z (yRoot z) = legA z := by
    change Real.sqrt (((1 : ℚ) : ℝ) - z) = Real.sqrt (1 - z)
    rw [Rat.cast_one]
  have b : S27.bExpr.value z (yRoot z) = legB z := by
    simp [S27.bExpr, S27.zExpr, Expression.value, legB]
  simp only [massExpr, totalLenExpr, A0Expr, B0Expr, akExpr, s26dExpr, s26kExpr,
    S27.zExpr, yExpr, Expression.value, s26Mass, totalLength, A0, B0, d, k, a, b]
  push_cast
  ring_nf

/-- Enclose the varying scalar root using monotonicity. Only point brackets
at the two ends are needed, even for a whole interval of parameters. -/
theorem root_window {z : ℝ} (Z Y : RationalInterval)
    (lo : (6/25 : ℝ) ≤ Z.lo) (hi : (Z.hi : ℝ) ≤ 1/4) (hz : Z.Contains z)
    (left : yRootBoxCheck (RationalInterval.point Z.lo) Y = true)
    (right : yRootBoxCheck (RationalInterval.point Z.hi) Y = true) :
    Y.Contains (yRoot z) := by
  have l : (Z.lo : ℝ) ≤ z := hz.1
  have u : z ≤ (Z.hi : ℝ) := hz.2
  have hs : z ∈ Icc (6/25 : ℝ) (1/4) := ⟨lo.trans l, u.trans hi⟩
  have a := yRootBoxCheck_sound (by linarith : (0:ℝ) < Z.lo) (by linarith)
    (RationalInterval.point_contains Z.lo) left
  have b := yRootBoxCheck_sound (by linarith : (0:ℝ) < Z.hi) (by linarith)
    (RationalInterval.point_contains Z.hi) right
  have h := yRoot_strictAntiOn.antitoneOn
  exact ⟨b.1.trans (h hs ⟨hs.1.trans u, hi⟩ u), (h ⟨lo, l.trans hs.2⟩ hs l).trans a.2⟩

def massCheck (Z Y : RationalInterval) : Bool :=
  yRootBoxCheck (RationalInterval.point Z.lo) Y &&
  yRootBoxCheck (RationalInterval.point Z.hi) Y &&
  massExpr.gridHi Z Y (419/200)

private theorem massCheck_sound {z : ℝ} (Z Y : RationalInterval)
    (lo : (6/25 : ℝ) ≤ Z.lo) (hi : (Z.hi : ℝ) ≤ 1/4) (hz : Z.Contains z)
    (hc : massCheck Z Y = true) : s26Mass z < 419/200 := by
  simp only [massCheck, Bool.and_eq_true] at hc
  have h := lt_of_gridHi hz (root_window Z Y lo hi hz hc.1.1 hc.1.2) hc.2
  rw [mass_value] at h
  push_cast at h
  exact h

set_option maxHeartbeats 0 in
theorem mass_bound {z : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) : s26Mass z < 419/200 := by
  have u : z ≤ (24056 / 100000 : ℝ) := by
    have h := zEvent_spec.1.2
    norm_num [zEventHi] at h
    linarith only [b, h]
  by_cases h : z ≤ 24028/100000
  · apply massCheck_sound ⟨6/25, 24028/100000⟩ ⟨2774/10000, 2778/10000⟩
    · norm_num
    · norm_num
    · norm_num [RationalInterval.Contains]; constructor <;> linarith only [a, h]
    · decide +kernel
  · apply massCheck_sound ⟨24028/100000, 24056/100000⟩ ⟨2771/10000, 2775/10000⟩
    · norm_num
    · norm_num
    · norm_num [RationalInterval.Contains]; constructor <;> linarith only [h, u]
    · decide +kernel

end Bellman.RightPilot
