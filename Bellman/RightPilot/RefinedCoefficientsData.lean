import Bellman.RightPilot.ExtensionDeriv

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Refined

def Z (j : Fin 40) : RationalInterval :=
  ⟨(4760 + j.val)/20000, (4761 + j.val)/20000⟩

def Y : Fin 40 → RationalInterval :=
  ![⟨27977012/100000000, 27982293/100000000⟩,
    ⟨27971739/100000000, 27977017/100000000⟩,
    ⟨27966470/100000000, 27971744/100000000⟩,
    ⟨27961203/100000000, 27966475/100000000⟩,
    ⟨27955939/100000000, 27961208/100000000⟩,
    ⟨27950678/100000000, 27955944/100000000⟩,
    ⟨27945420/100000000, 27950683/100000000⟩,
    ⟨27940165/100000000, 27945425/100000000⟩,
    ⟨27934913/100000000, 27940170/100000000⟩,
    ⟨27929663/100000000, 27934918/100000000⟩,
    ⟨27924417/100000000, 27929668/100000000⟩,
    ⟨27919174/100000000, 27924422/100000000⟩,
    ⟨27913933/100000000, 27919179/100000000⟩,
    ⟨27908696/100000000, 27913938/100000000⟩,
    ⟨27903461/100000000, 27908701/100000000⟩,
    ⟨27898229/100000000, 27903466/100000000⟩,
    ⟨27893001/100000000, 27898234/100000000⟩,
    ⟨27887775/100000000, 27893006/100000000⟩,
    ⟨27882552/100000000, 27887780/100000000⟩,
    ⟨27877332/100000000, 27882557/100000000⟩,
    ⟨27872115/100000000, 27877337/100000000⟩,
    ⟨27866900/100000000, 27872120/100000000⟩,
    ⟨27861689/100000000, 27866905/100000000⟩,
    ⟨27856481/100000000, 27861694/100000000⟩,
    ⟨27851275/100000000, 27856486/100000000⟩,
    ⟨27846072/100000000, 27851280/100000000⟩,
    ⟨27840872/100000000, 27846077/100000000⟩,
    ⟨27835676/100000000, 27840877/100000000⟩,
    ⟨27830481/100000000, 27835681/100000000⟩,
    ⟨27825290/100000000, 27830486/100000000⟩,
    ⟨27820102/100000000, 27825295/100000000⟩,
    ⟨27814917/100000000, 27820107/100000000⟩,
    ⟨27809734/100000000, 27814922/100000000⟩,
    ⟨27804554/100000000, 27809739/100000000⟩,
    ⟨27799378/100000000, 27804559/100000000⟩,
    ⟨27794204/100000000, 27799383/100000000⟩,
    ⟨27789032/100000000, 27794209/100000000⟩,
    ⟨27783864/100000000, 27789037/100000000⟩,
    ⟨27778699/100000000, 27783869/100000000⟩,
    ⟨27773536/100000000, 27778704/100000000⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem roots_checked : ∀ j : Fin 40,
    yRootBoxCheck (.point (Z j).lo) (Y j) = true ∧
    yRootBoxCheck (.point (Z j).hi) (Y j) = true := by
  decide +kernel

theorem cover {z : ℝ} (hz : z ∈ Icc (238/1000 : ℝ) (6/25)) :
    ∃ j : Fin 40, (Z j).Contains z := by
  have aux (n : ℕ) (z : ℝ) (hl : (4760:ℝ) ≤ 20000*z) (hu : 20000*z ≤ 4761+n) :
      ∃ j : ℕ, j ≤ n ∧ (4760:ℝ)+j ≤ 20000*z ∧ 20000*z ≤ 4761+j := by
    induction n with
    | zero => exact ⟨0, le_rfl, by simpa using hl, by simpa using hu⟩
    | succ n ih =>
      by_cases h : 20000*z ≤ 4761+(n:ℝ)
      · obtain ⟨j,hj,h1,h2⟩ := ih h
        exact ⟨j, hj.trans (Nat.le_succ _), h1, h2⟩
      · refine ⟨n+1, le_rfl, ?_, ?_⟩ <;> push_cast at * <;> linarith
  obtain ⟨j, hj, hl, hu⟩ := aux 39 z (by linarith only [hz.1])
    (by norm_num; linarith only [hz.2])
  refine ⟨⟨j, by omega⟩, ?_⟩
  simp only [Z, RationalInterval.Contains]
  push_cast
  constructor <;> linarith

theorem root_window {z : ℝ} (j : Fin 40) (hz : (Z j).Contains z) :
    (Y j).Contains (yRoot z) := by
  have hlo : (2377/10000 : ℝ) ≤ (Z j).lo := by
    simp only [Z]; push_cast
    have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    linarith
  have hhi : ((Z j).hi : ℝ) ≤ 1/4 := by
    simp only [Z]; push_cast
    have : (j.val : ℝ) ≤ 39 := by exact_mod_cast (show j.val ≤ 39 by omega)
    linarith
  have hzl : ((Z j).lo : ℝ) ≤ z := hz.1
  have hzu : z ≤ ((Z j).hi : ℝ) := hz.2
  have hs : z ∈ Icc (2377/10000 : ℝ) (1/4) := ⟨hlo.trans hzl, hzu.trans hhi⟩
  have a := yRootBoxCheck_sound (by linarith only [hlo] : (0:ℝ) < (Z j).lo)
    (by linarith only [hzl, hs.2]) (RationalInterval.point_contains (Z j).lo) (roots_checked j).1
  have b := yRootBoxCheck_sound (by linarith only [hlo, hzl, hzu] : (0:ℝ) < (Z j).hi)
    (by linarith only [hhi]) (RationalInterval.point_contains (Z j).hi) (roots_checked j).2
  have h := ExtensionDeriv.yRoot_strictAntiOn.antitoneOn
  exact ⟨b.1.trans (h hs ⟨hs.1.trans hzu, hhi⟩ hzu),
    (h ⟨hlo, hzl.trans hs.2⟩ hs hzl).trans a.2⟩

end Bellman.RightPilot.Refined
