import Bellman.RightPilot.Arc25.SmallCoefficientData
import Bellman.RightPilot.Arc25.SmallRootMonotone

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.RightPilot.Scalar
open Bellman.SO2.RationalInterval.Expression
namespace Bellman.RightPilot.Arc25.SmallCoefficients

def check (j : Fin 40) : Bool :=
  yRootBoxCheck (.point (Z j).lo) (Y j) &&
  yRootBoxCheck (.point (Z j).hi) (Y j) &&
  L.gridLo (Z j) (Y j) (92/100) && L.gridHi (Z j) (Y j) (94/100) &&
  nuExpr.gridLo (Z j) (Y j) (579/1000) && nuExpr.gridHi (Z j) (Y j) (59/100) &&
  etaExpr.gridLo (Z j) (Y j) (483/1000) && etaExpr.gridHi (Z j) (Y j) (489/1000) &&
  lam1Expr.gridHi (Z j) (Y j) (957/1000) && lam2Expr.gridHi (Z j) (Y j) 0

private theorem cover_aux (n : ℕ) (z : ℝ) (hl : (9480:ℝ) ≤ 40000*z)
    (hu : 40000*z ≤ 9481+n) :
    ∃ j : ℕ, j ≤ n ∧ (9480:ℝ)+j ≤ 40000*z ∧ 40000*z ≤ 9481+j := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simpa using hl,by simpa using hu⟩
  | succ n ih =>
    by_cases h : 40000*z ≤ 9481+(n:ℝ)
    · obtain ⟨j,hj,h1,h2⟩ := ih h
      exact ⟨j,hj.trans (Nat.le_succ _),h1,h2⟩
    · refine ⟨n+1,le_rfl,?_,?_⟩ <;> push_cast at * <;> linarith

theorem cover {z : ℝ} (hz : z ∈ Icc (237/1000:ℝ) (119/500)) :
    ∃ j : Fin 40, (Z j).Contains z := by
  obtain ⟨j,hj,hl,hu⟩ := cover_aux 39 z (by linarith only [hz.1])
    (by norm_num; linarith only [hz.2])
  refine ⟨⟨j,by omega⟩,?_⟩
  simp only [Z,RationalInterval.Contains]
  push_cast
  constructor <;> linarith

/-- A checked cell gives the root and the coefficient bounds simultaneously. -/
theorem cell_bounds {z : ℝ} (j : Fin 40) (hz : (Z j).Contains z)
    (hc : check j = true) (hz0 : 0 < z) (hz1 : z < 3/4) :
    lam1 z (yRoot z) + lam2 z (yRoot z) ∈ Icc (92/100:ℝ) (94/100) ∧
    nu z (yRoot z) ∈ Icc (579/1000:ℝ) (59/100) ∧
    eta z (yRoot z) ∈ Icc (483/1000:ℝ) (489/1000) ∧
    lam1 z (yRoot z) ≤ 957/1000 ∧ lam2 z (yRoot z) ≤ 0 := by
  simp only [check,Bool.and_eq_true] at hc
  have hzl : ((Z j).lo : ℝ) ≤ z := hz.1
  have hzu : z ≤ ((Z j).hi : ℝ) := hz.2
  have hlo : (237/1000 : ℝ) ≤ (Z j).lo := by
    simp only [Z]; push_cast
    have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    linarith
  have hhi : ((Z j).hi : ℝ) ≤ 119/500 := by
    simp only [Z]; push_cast
    have : (j.val : ℝ) ≤ 39 := by exact_mod_cast (show j.val ≤ 39 by omega)
    linarith
  have a := yRootBoxCheck_sound (by linarith only [hlo] : (0:ℝ) < (Z j).lo)
    (by linarith only [hzl, hzu, hhi]) (RationalInterval.point_contains (Z j).lo)
    hc.1.1.1.1.1.1.1.1.1
  have b := yRootBoxCheck_sound (by linarith only [hlo, hzl, hzu] : (0:ℝ) < (Z j).hi)
    (by linarith only [hhi]) (RationalInterval.point_contains (Z j).hi)
    hc.1.1.1.1.1.1.1.1.2
  have h := SmallRootMonotone.yRoot_strictAntiOn.antitoneOn
  have hy : (Y j).Contains (yRoot z) :=
    ⟨b.1.trans (h ⟨hlo.trans hzl, by linarith only [hzu, hhi]⟩
      ⟨by linarith only [hlo, hzl, hzu], by linarith only [hhi]⟩ hzu),
      (h ⟨hlo, by linarith only [hzl, hzu, hhi]⟩
      ⟨hlo.trans hzl, by linarith only [hzu, hhi]⟩ hzl).trans a.2⟩
  have hL := lt_of_gridLo hz hy hc.1.1.1.1.1.1.1.2
  have hL' := lt_of_gridHi hz hy hc.1.1.1.1.1.1.2
  have hN := lt_of_gridLo hz hy hc.1.1.1.1.1.2
  have hN' := lt_of_gridHi hz hy hc.1.1.1.1.2
  have hE := lt_of_gridLo hz hy hc.1.1.1.2
  have hE' := lt_of_gridHi hz hy hc.1.1.2
  have h1 := lt_of_gridHi hz hy hc.1.2
  have h2 := lt_of_gridHi hz hy hc.2
  rw [L_val] at hL hL'
  rw [nuExpr_val] at hN hN'
  rw [etaExpr_val] at hE hE'
  rw [lam1Expr_val] at h1
  rw [lam2Expr_val] at h2
  push_cast at *
  exact ⟨⟨hL.le,hL'.le⟩,⟨hN.le,hN'.le⟩,⟨hE.le,hE'.le⟩,h1.le,h2.le⟩

end Bellman.RightPilot.Arc25.SmallCoefficients


