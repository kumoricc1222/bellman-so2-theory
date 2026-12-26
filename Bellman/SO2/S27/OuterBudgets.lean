import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Bellman.SO2.S27.OuterProjections
import Bellman.SO2.S27.TransferRows.All

namespace Bellman.SO2.S27
open Set

/-- The three real inequalities used by the clean outer force estimates
hold over the entire closed seven-segment branch. -/
theorem clean_outer_budgets (z : Icc (1/4 : ℝ) S28.e27) :
    let l := (branchAngles z).1
    let p := entryAngle z l
    let q := (branchAngles z).2
    let θ := S28.theta z
    let Δ := q-p
    let ν := cornerMass z l
    (legA z+legB z)*Δ+legB z*ν ≤ 2*inwardSlope l p q θ ∧
    4*Real.sin ((q+θ)/2) ≤ 1 ∧
    legA z*Δ*Real.sin ((q+θ)/2) ≤ Real.cos ((q+θ)/2-l) := by
  let l := (branchAngles z).1
  let p := entryAngle z l
  let q := (branchAngles z).2
  let θ := S28.theta z
  let Δ := q-p
  let ν := cornerMass z l
  let δ := delta z l
  obtain ⟨hA,hentry⟩ := outerAngles_branch z
  obtain ⟨hQ,hU,hL,hW,hBand⟩ := TransferRows.projection_box_bounds z
  have hQ : q ≤ -13/50 := hQ
  have hU : q+θ ≤ 29/100 := hU
  have hL : -4/5 ≤ l := hL
  have hW : θ+q-l ≤ 11/10 := hW
  have hpq : p ≤ q := hA.ordered
  have hlq : l ≤ q := hA.entry.trans hpq
  have hl0 : l ≤ 0 := hlq.trans hA.stop
  have hδ : 0 ≤ δ := by
    have hh := (branch_angle_constraints z).2.1
    change θ ≤ -l at hh
    change 0 ≤ -θ-l
    linarith only [hh]
  have ht : θ ≤ Real.pi/4 := by
    have hh := (branch_angle_constraints z).2.2.1
    change -l ≤ Real.pi/4 at hh
    change 0 ≤ -θ-l at hδ
    linarith only [hδ,hh]
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hpq
  have hS : θ-Δ = δ-q := by change θ-(q-(-2*θ-l)) = -θ-l-q; ring
  have h₁ : (1:ℝ)/4 ≤ Real.sin (θ-Δ) := by
    have hs := Real.sin_gt_sub_cube (x := (13:ℝ)/50) (by norm_num) (by norm_num)
    have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ (13:ℝ)/50 by linarith only [Real.pi_pos])
      (show θ-Δ ≤ Real.pi/2 from (sub_le_self θ hΔ).trans
        (ht.trans (by linarith only [Real.pi_pos])))
      (show (13:ℝ)/50 ≤ θ-Δ by rw [hS]; linarith only [hQ,hδ])
    linarith only [hs,hsin]
  have h₂ : (1:ℝ)/4 ≤ Real.cos (θ+q-l) := by
    have hzero : 0 ≤ θ+q-l := by linarith only [hA.theta,hlq]
    have hs := (sq_le_sq₀ hzero (by norm_num : (0:ℝ) ≤ 11/10)).mpr hW
    nlinarith only [hs,Real.one_sub_sq_div_two_le_cos (x := θ+q-l)]
  have h₃ : (1:ℝ)/4 ≤ Real.cos l := by
    rw [← Real.cos_neg]
    have hs := (sq_le_sq₀ (neg_nonneg.mpr hl0) (by norm_num : (0:ℝ) ≤ 4/5)).mpr
      (by linarith only [hL])
    nlinarith only [hs,Real.one_sub_sq_div_two_le_cos (x := -l)]
  have hMu : (1:ℝ)/4 ≤ inwardSlope l p q θ := le_min h₂ (le_min h₁ h₃)
  have hb0 : 0 ≤ legB z := Real.sqrt_nonneg _
  have ha0 : 0 ≤ legA z := Real.sqrt_nonneg _
  have hz0 : 0 ≤ (z:ℝ) := by linarith only [z.2.1]
  have hz1 : (z:ℝ) ≤ 1 := by linarith only [z.2.2,S28.e27_mem_Ioo.2]
  have hD : Δ+ν ≤ q-l := by
    have h := Real.sin_le hδ
    change q-(-2*θ-l)+2*Real.sin (-θ-l) ≤ q-l
    dsimp only [δ] at h
    change Real.sin (-θ-l) ≤ -θ-l at h
    linarith only [h]
  have hMass : (legA z+legB z)*Δ+legB z*ν ≤ (1:ℝ)/2 := by
    have hh := mul_le_mul_of_nonneg_left hD hb0
    rcases hBand with ⟨hzL,hd,hwidth⟩ | ⟨hzH,hd,hwidth⟩
    · have ha : legA z ≤ 87/100 := by
        apply (sq_le_sq₀ ha0 (by norm_num)).mp
        rw [legA_sq hz1]; linarith only [z.2.1]
      have hb : legB z ≤ 53/100 := by
        apply (sq_le_sq₀ hb0 (by norm_num)).mp
        rw [legB_sq hz0]; linarith only [hzL]
      have h₁ := mul_le_mul ha hd hΔ (by norm_num : (0:ℝ) ≤ 87/100)
      have h₂ := mul_le_mul hb hwidth (sub_nonneg.mpr hlq) (by norm_num : (0:ℝ) ≤ 53/100)
      nlinarith only [h₁,h₂,hh]
    · have ha : legA z ≤ 85/100 := by
        apply (sq_le_sq₀ ha0 (by norm_num)).mp
        rw [legA_sq hz1]; linarith only [hzH]
      have hb : legB z ≤ 56/100 := by
        apply (sq_le_sq₀ hb0 (by norm_num)).mp
        rw [legB_sq hz0]; linarith only [z.2.2,S28.e27_mem_Ioo.2]
      have h₁ := mul_le_mul ha hd hΔ (by norm_num : (0:ℝ) ≤ 85/100)
      have h₂ := mul_le_mul hb hwidth (sub_nonneg.mpr hlq) (by norm_num : (0:ℝ) ≤ 56/100)
      nlinarith only [h₁,h₂,hh]
  have hU0 : 0 ≤ q+θ := by
    have h := hentry
    change -θ ≤ p at h
    linarith only [h,hpq]
  have hSin := Real.sin_le (x := (q+θ)/2) (by linarith only [hU0])
  have hSin' : Real.sin ((q+θ)/2) ≤ 29/200 := by linarith only [hU,hSin]
  have hχ : (1:ℝ)/2 ≤ Real.cos ((q+θ)/2-l) := by
    have hu : (q+θ)/2-l ≤ 1 := by linarith only [hU,hL]
    have h0 : 0 ≤ (q+θ)/2-l := by linarith only [hU0,hl0]
    have hs := (sq_le_sq₀ h0 zero_le_one).mpr hu
    nlinarith only [hs,Real.one_sub_sq_div_two_le_cos (x := (q+θ)/2-l)]
  have hΔ' : Δ ≤ 29/100 := by
    rcases hBand with h | h
    · exact h.2.1.trans (by norm_num)
    · exact h.2.1
  have ha1 : legA z ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [hz0])
  have hprod : legA z*Δ ≤ 29/100 := (mul_le_of_le_one_left hΔ ha1).trans hΔ'
  have hprod' := mul_le_mul_of_nonneg_left hSin' (mul_nonneg ha0 hΔ)
  have hprod'' := mul_le_mul_of_nonneg_right hprod (by norm_num : (0:ℝ) ≤ 29/200)
  exact ⟨hMass.trans (by linarith only [hMu]),by linarith only [hSin'],by linarith only [hprod',hprod'',hχ]⟩

end Bellman.SO2.S27
