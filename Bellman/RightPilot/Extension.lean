import Bellman.RightPilot.ExtensionData
import Bellman.RightPilot.ExtensionDeriv

open Set Bellman.SO2 Bellman.SO2.S26
open Bellman.RightPilot.Scalar
open Bellman.SO2.RationalInterval.Expression
namespace Bellman.RightPilot.Extension

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ j : Fin 23, ok j = true := by
  decide +kernel

private theorem root_window_ext {z : ℝ} (j : Fin 23) (hz : (Z j).Contains z)
    (hl : yRootBoxCheck (.point (Z j).lo) (Y j) = true)
    (hr : yRootBoxCheck (.point (Z j).hi) (Y j) = true) :
    (Y j).Contains (yRoot z) := by
  have hlo : (2377/10000 : ℝ) ≤ (Z j).lo := by
    simp only [Z]; push_cast
    have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    linarith
  have hhi : ((Z j).hi : ℝ) ≤ 1/4 := by
    simp only [Z]; push_cast
    have : (j.val : ℝ) ≤ 22 := by exact_mod_cast (show j.val ≤ 22 by omega)
    linarith
  have hs : z ∈ Icc (2377/10000 : ℝ) (1/4) :=
    ⟨hlo.trans hz.1, hz.2.trans hhi⟩
  have hzl : ((Z j).lo : ℝ) ≤ z := hz.1
  have hzu : z ≤ ((Z j).hi : ℝ) := hz.2
  have a := yRootBoxCheck_sound (by linarith only [hlo] : (0:ℝ) < (Z j).lo)
    (by linarith only [hzl, hs.2]) (RationalInterval.point_contains (Z j).lo) hl
  have b := yRootBoxCheck_sound (by linarith only [hlo, hzl, hzu] : (0:ℝ) < (Z j).hi)
    (by linarith only [hhi]) (RationalInterval.point_contains (Z j).hi) hr
  have h := ExtensionDeriv.yRoot_strictAntiOn.antitoneOn
  exact ⟨b.1.trans (h hs ⟨hs.1.trans hz.2, hhi⟩ hz.2),
    (h ⟨hlo, hz.1.trans hs.2⟩ hs hz.1).trans a.2⟩
private theorem cover {z : ℝ} (hz : z ∈ Icc (2377/10000 : ℝ) (6/25)) :
    ∃ j : Fin 23, (Z j).Contains z := by
  have aux (n : ℕ) (z : ℝ) (hl : (2377:ℝ) ≤ 10000*z) (hu : 10000*z ≤ 2378+n) :
      ∃ j : ℕ, j ≤ n ∧ (2377:ℝ)+j ≤ 10000*z ∧ 10000*z ≤ 2378+j := by
    induction n with
    | zero => exact ⟨0, le_rfl, by simpa using hl, by simpa using hu⟩
    | succ n ih =>
      by_cases h : 10000*z ≤ 2378+(n:ℝ)
      · obtain ⟨j, hj, h1, h2⟩ := ih h
        exact ⟨j, hj.trans (Nat.le_succ _), h1, h2⟩
      · refine ⟨n+1, le_rfl, ?_, ?_⟩ <;> push_cast at * <;> linarith
  obtain ⟨j, hj, hl, hu⟩ := aux 22 z (by linarith [hz.1]) (by norm_num; linarith only [hz.2])
  refine ⟨⟨j, by omega⟩, ?_⟩
  simp only [Z, RationalInterval.Contains]
  push_cast
  constructor <;> linarith

/-- The root and all calibration weights are enclosed on the extended slab. -/
theorem bounds {z : ℝ} (hz : z ∈ Icc (2377/10000 : ℝ) (6/25)) :
    lam2 z (yRoot z) ≤ 0 ∧
      lam1 z (yRoot z) + lam2 z (yRoot z) ∈ Icc (92/100 : ℝ) (96/100) ∧
      nu z (yRoot z) ∈ Icc (56/100 : ℝ) (585/1000) ∧
      eta z (yRoot z) ∈ Icc (48/100 : ℝ) (494/1000) := by
  obtain ⟨j, hj⟩ := cover hz
  have hc := checked j
  simp only [ok, Bool.and_eq_true] at hc
  have hy := root_window_ext j hj hc.1.1.1.1.1.1.1.1 hc.1.1.1.1.1.1.1.2
  have h2 := lt_of_gridHi hj hy hc.1.1.1.1.1.1.2
  rw [Scalar.lam2Expr_val] at h2
  have hL1 := lt_of_gridLo hj hy hc.1.1.1.1.1.2
  have hL2 := lt_of_gridHi hj hy hc.1.1.1.1.2
  have hN1 := lt_of_gridLo hj hy hc.1.1.1.2
  have hN2 := lt_of_gridHi hj hy hc.1.1.2
  have hE1 := lt_of_gridLo hj hy hc.1.2
  have hE2 := lt_of_gridHi hj hy hc.2
  rw [Scalar.L_val] at hL1 hL2
  rw [Scalar.nuExpr_val] at hN1 hN2
  rw [Scalar.etaExpr_val] at hE1 hE2
  push_cast at *
  exact ⟨h2.le, ⟨hL1.le, hL2.le⟩, ⟨hN1.le, hN2.le⟩, ⟨hE1.le, hE2.le⟩⟩

theorem lam2_nonpos_extended {z : ℝ} (a : 119/500 ≤ z) (b : z ≤ 6/25) :
    lam2 z (yRoot z) ≤ 0 :=
  (bounds ⟨by linarith, b⟩).1


/-- A uniform root enclosure on the extended parameter slab. -/
theorem root_bounds {z : ℝ} (hz : z ∈ Icc (2377/10000 : ℝ) (6/25)) :
    yRoot z ∈ Icc (2777/10000 : ℝ) (2803/10000) := by
  let Y0 : RationalInterval := ⟨2777/10000, 2803/10000⟩
  have hl : yRootBoxCheck (.point (2377/10000)) Y0 = true := by decide +kernel
  have hr : yRootBoxCheck (.point (6/25)) Y0 = true := by decide +kernel
  have h1 := yRootBoxCheck_sound (by norm_num : (0:ℝ) < 2377/10000)
    (by norm_num : (2377/10000:ℝ) < 3/4) (by simpa using RationalInterval.point_contains (2377/10000 : ℚ)) hl
  have h2 := yRootBoxCheck_sound (by norm_num : (0:ℝ) < 6/25)
    (by norm_num : (6/25:ℝ) < 3/4) (by simpa using RationalInterval.point_contains (6/25 : ℚ)) hr
  have hm := ExtensionDeriv.yRoot_strictAntiOn.antitoneOn
  have hz' : z ∈ Icc (2377/10000 : ℝ) (1/4) := ⟨hz.1, by linarith [hz.2]⟩
  have hleft : (2377/10000:ℝ) ∈ Icc (2377/10000:ℝ) (1/4) := by norm_num
  have hright : (6/25:ℝ) ∈ Icc (2377/10000:ℝ) (1/4) := by norm_num
  norm_num [Y0, RationalInterval.Contains] at h1 h2
  exact ⟨h2.1.trans (hm hz' hright hz.2), (hm hleft hz' hz.1).trans h1.2⟩
end Bellman.RightPilot.Extension
