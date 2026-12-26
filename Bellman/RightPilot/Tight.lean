import Bellman.RightPilot.Coarse

open Set Bellman.SO2 Bellman.SO2.S26
open Bellman.SO2.RationalInterval.Expression
namespace Bellman.RightPilot
open Scalar

private def horiz : RationalInterval.Expression :=
  .sub (.mul (.sub (.const 1) S27.zExpr) L) etaExpr

def Tight (z : ℝ) : Prop :=
  lam1 z (yRoot z) ≤ 9584/10000 ∧ 4915/10000 ≤ eta z (yRoot z) ∧
  (1-z)*(lam1 z (yRoot z)+lam2 z (yRoot z)) - eta z (yRoot z) ≤ 2365/10000

private theorem tight_band {z : ℝ} (Z Y : RationalInterval)
    (lo : (6/25 : ℝ) ≤ Z.lo) (hi : (Z.hi : ℝ) ≤ 1/4) (hz : Z.Contains z)
    (h : yRootBoxCheck (.point Z.lo) Y = true ∧ yRootBoxCheck (.point Z.hi) Y = true ∧
      lam1Expr.gridHi Z Y (9584/10000) = true ∧ etaExpr.gridLo Z Y (4915/10000) = true ∧
      horiz.gridHi Z Y (2365/10000) = true) : Tight z := by
  have hy := root_window Z Y lo hi hz h.1 h.2.1
  have x := (lt_of_gridHi hz hy h.2.2.1).le
  have y := (lt_of_gridLo hz hy h.2.2.2.1).le
  have v := (lt_of_gridHi hz hy h.2.2.2.2).le
  have he : horiz.value z (yRoot z) =
      (1-z)*(lam1 z (yRoot z)+lam2 z (yRoot z)) - eta z (yRoot z) := by
    simp only [horiz, RationalInterval.Expression.value, L_val, etaExpr_val, S27.zExpr, Rat.cast_one]
  rw [he] at v
  rw [lam1Expr_val] at x
  rw [etaExpr_val] at y
  push_cast at x y v
  exact ⟨x,y,v⟩

set_option maxHeartbeats 0 in
theorem tight_weights {z : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) : Tight z := by
  have u := zEvent_spec.1.2
  norm_num [zEventHi] at u
  by_cases h0 : z ≤ 6003/25000
  · apply tight_band ⟨6/25, 6003/25000⟩ ⟨2776114/10000000, 2777356/10000000⟩
    · norm_num
    · norm_num
    · norm_num [RationalInterval.Contains]; constructor <;> linarith only [a,h0]
    · decide +kernel
  by_cases h1 : z ≤ 3003/12500
  · apply tight_band ⟨6003/25000, 3003/12500⟩ ⟨2774877/10000000, 2776119/10000000⟩
    · norm_num
    · norm_num
    · norm_num [RationalInterval.Contains]; constructor <;> linarith only [h0,h1]
    · decide +kernel
  by_cases h2 : z ≤ 6009/25000
  · apply tight_band ⟨3003/12500, 6009/25000⟩ ⟨2773643/10000000, 2774882/10000000⟩
    · norm_num
    · norm_num
    · norm_num [RationalInterval.Contains]; constructor <;> linarith only [h1,h2]
    · decide +kernel
  by_cases h3 : z ≤ 1503/6250
  · apply tight_band ⟨6009/25000, 1503/6250⟩ ⟨2772410/10000000, 2773648/10000000⟩
    · norm_num
    · norm_num
    · norm_num [RationalInterval.Contains]; constructor <;> linarith only [h2,h3]
    · decide +kernel
  apply tight_band ⟨1503/6250, 12027646212601/50000000000000⟩ ⟨2771661/10000000, 2772415/10000000⟩
  · norm_num
  · norm_num
  · norm_num [RationalInterval.Contains]; constructor <;> linarith only [h3,b,u]
  · decide +kernel

end Bellman.RightPilot
