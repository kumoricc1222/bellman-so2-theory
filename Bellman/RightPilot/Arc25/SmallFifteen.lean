import Bellman.RightPilot.Arc25.SmallCoefficients
import Bellman.RightPilot.ColumnIdentity
import Mathlib.Data.Real.Pi.Bounds

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Arc25

private theorem fifteen_identity {z σ : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    aePrefixForce z σ 1 (small z σ) 15 =
      ⟨lam1 z (yRoot z) + (77/100 - 3/2 * legA z)*σ -
          legB z * Real.sin σ * (nu z (yRoot z) + 29/20*σ),
        legB z * Real.cos σ * (nu z (yRoot z) + 29/20*σ)⟩ := by
  rw [prefix_columns hz]
  apply Complex.ext <;>
    simp [Fin.sum_univ_succ, columns, pick3, pick2, Nat.testBit, small,
      Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      lam2, smul_eq_mul] <;> ring

theorem small_fifteen {z σ : ℝ} (hz : z ∈ Icc (237/1000 : ℝ) (119/500))
    (hs : σ ∈ Icc (0:ℝ) (1/100))
    (hl : 92/100 ≤ lam1 z (yRoot z) + lam2 z (yRoot z))
    (hn : nu z (yRoot z) ∈ Icc (579/1000:ℝ) (59/100))
    (h1 : lam1 z (yRoot z) ≤ 957/1000)
    (h2 : lam2 z (yRoot z) ≤ 0) :
    ‖aePrefixForce z σ 1 (small z σ) 15‖ ≤ 1 := by
  have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have ha : (87/100:ℝ) ≤ legA z := by
    apply (Real.le_sqrt (by norm_num) (by linarith [hz.2])).2
    nlinarith only [hz.2]
  have ha1 : legA z ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hz'.1]⟩
  have hb : legB z ≤ (488/1000:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [hz.2]⟩
  have hb0 : 0 ≤ legB z := Real.sqrt_nonneg _
  have hsin : 0 ≤ Real.sin σ ∧ Real.sin σ ≤ 1/100 := by
    refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_gt_three]), ?_⟩
    exact (le_abs_self _).trans ((Real.abs_sin_le_abs.trans (abs_of_nonneg hs.1).le).trans hs.2)
  have hc : 0 ≤ Real.cos σ := by
    have hh := Real.one_sub_sq_div_two_le_cos (x := σ)
    nlinarith only [hh, hs.1, hs.2, mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  have hn0 : 0 ≤ nu z (yRoot z) + 29/20*σ := by linarith only [hn.1, hs.1]
  have hn1 : nu z (yRoot z) + 29/20*σ ≤ 59/100 + 29/20*σ := by linarith only [hn.2]
  have hp0 : 0 ≤ legB z * Real.sin σ * (nu z (yRoot z) + 29/20*σ) :=
    mul_nonneg (mul_nonneg hb0 hsin.1) hn0
  have hp1 : legB z * Real.sin σ * (nu z (yRoot z) + 29/20*σ) ≤ 1/100 := by
    calc
      _ ≤ ((488/1000:ℝ)*(1/100))*(59/100+29/20*(1/100)) :=
        mul_le_mul (mul_le_mul hb hsin.2 hsin.1 (by norm_num))
          (by linarith only [hn1, hs.2]) hn0 (by norm_num)
      _ ≤ _ := by norm_num
  let X := lam1 z (yRoot z) + (77/100 - 3/2 * legA z)*σ -
    legB z * Real.sin σ * (nu z (yRoot z) + 29/20*σ)
  let Y := legB z * Real.cos σ * (nu z (yRoot z) + 29/20*σ)
  have hx0 : 0 ≤ X := by
    dsimp [X]
    have hh := mul_le_mul_of_nonneg_right ha1 hs.1
    linarith only [hl, h2, hh, hp1, hs.1, hs.2]
  have hx1 : X ≤ 957/1000 - 53/100*σ := by
    dsimp [X]
    have hh := mul_le_mul_of_nonneg_right ha hs.1
    linarith only [h1, hh, hp0, hs.1]
  have hy0 : 0 ≤ Y := mul_nonneg (mul_nonneg hb0 hc) hn0
  have hy1 : Y ≤ (488/1000:ℝ)*(59/100 + 29/20*σ) := by
    dsimp [Y]
    have hh : legB z * Real.cos σ ≤ (488/1000:ℝ) := by
      calc
        _ ≤ (488/1000:ℝ)*1 := mul_le_mul hb (Real.cos_le_one _) hc (by norm_num)
        _ = _ := by ring
    exact mul_le_mul hh hn1 hn0 (by norm_num)
  have hx2 := (sq_le_sq₀ hx0 (by linarith only [hx0, hx1, hs.2] : 0 ≤ (957/1000:ℝ)-53/100*σ)).2 hx1
  have hy2 := (sq_le_sq₀ hy0 (by linarith only [hy0, hy1] : 0 ≤ (488/1000:ℝ)*(59/100+29/20*σ))).2 hy1
  have hsq : σ^2 ≤ (1/100:ℝ)*σ := by
    nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  rw [fifteen_identity hz']
  change ‖(⟨X, Y⟩ : ℂ)‖ ≤ 1
  have hh : ‖(⟨X,Y⟩ : ℂ)‖ ^ 2 = X^2 + Y^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsum : X^2 + Y^2 ≤ 1 := by
    calc
      _ ≤ (957/1000 - 53/100*σ)^2 + (488/1000*(59/100 + 29/20*σ))^2 := add_le_add hx2 hy2
      _ ≤ 1 := by nlinarith only [hsq, hs.1]
  nlinarith only [hh, hsum, norm_nonneg (⟨X,Y⟩ : ℂ)]

end Bellman.RightPilot.Arc25


