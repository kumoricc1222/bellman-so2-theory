import Bellman.RightPilot.SmallUnit
import Bellman.RightPilot.Mass

open Set Bellman.SO2 Bellman.SO2.S26
open Bellman.SO2.RationalInterval Expression
namespace Bellman.RightPilot

def coreExpr : Expression :=
  .sub (.const 0) (.add (.div (.mul (.const 2) (.mul S27.bExpr yExpr)) A0Expr) lam2Expr)

private theorem core_value (z y : ℝ) :
    coreExpr.value z y = -(2*(legB z*y/A0 z y) + lam2 z y) := by
  have ha : S27.aExpr.value z y = legA z := by
    change Real.sqrt (((1 : ℚ) : ℝ) - z) = Real.sqrt (1-z)
    rw [Rat.cast_one]
  have hb : S27.bExpr.value z y = legB z := by simp [S27.bExpr, S27.zExpr, Expression.value, legB]
  have hz : S27.zExpr.value z y = z := rfl
  have hy : yExpr.value z y = y := rfl
  simp only [coreExpr, lam2Expr, etaExpr, nuExpr, A0Expr, B0Expr, akExpr,
    s26dExpr, s26kExpr, Expression.value, ha, hb, hz, hy]
  simp only [A0, B0, d, k, lam2, eta, nu]
  push_cast
  ring
set_option maxHeartbeats 0 in
private theorem coreCheck_sound {z : ℝ} (Z Y : RationalInterval)
    (lo : (6/25 : ℝ) ≤ Z.lo) (hi : (Z.hi : ℝ) ≤ 1/4) (hz : Z.Contains z)
    (h : yRootBoxCheck (.point Z.lo) Y = true ∧
         yRootBoxCheck (.point Z.hi) Y = true ∧ coreExpr.gridHi Z Y 0 = true) :
    0 ≤ 2*(legB z*yRoot z/A0 z (yRoot z)) + lam2 z (yRoot z) := by
  have hy := root_window Z Y lo hi hz h.1 h.2.1
  have h' := lt_of_gridHi hz hy h.2.2
  rw [core_value] at h'
  norm_num at h'
  linarith only [h']

set_option maxHeartbeats 0 in
theorem small_core_bound {z : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) :
    0 ≤ 2*(legB z*yRoot z/A0 z (yRoot z)) + lam2 z (yRoot z) := by
  have u : z ≤ (24056/100000 : ℝ) := by
    have h := zEvent_spec.1.2
    norm_num [zEventHi] at h
    linarith only [b, h]
  by_cases h : z ≤ 24028/100000
  · apply coreCheck_sound ⟨6/25, 24028/100000⟩ ⟨2774/10000, 2778/10000⟩
    · norm_num
    · norm_num
    · norm_num [RationalInterval.Contains]; constructor <;> linarith only [a, h]
    · decide +kernel
  · apply coreCheck_sound ⟨24028/100000, 24056/100000⟩ ⟨2771/10000, 2775/10000⟩
    · norm_num
    · norm_num
    · norm_num [RationalInterval.Contains]; constructor <;> linarith only [h, u]
    · decide +kernel

theorem small_norm_1536 {z : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) :
    ‖aePrefixForce z 0 1 (small z 0) 1536‖ ≤ 1 := by
  have hz : z ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [a], by linarith only [b, zEvent_mem_slab.2]⟩
  exact small_norm_1536_le hz (by linarith only [b, zEvent_mem_slab.2])
    (lam2_nonpos_below a b) (small_core_bound a b)

end Bellman.RightPilot
