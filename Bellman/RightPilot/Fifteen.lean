import Bellman.RightPilot.Coarse
import Bellman.RightPilot.ColumnIdentity
import Mathlib.Data.Real.Pi.Bounds

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot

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

theorem fifteen_bound {z σ : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent)
    (hs : σ ∈ Icc (0:ℝ) (1/100)) (h : lam1 z (yRoot z) ≤ 9584/10000) :
    ‖aePrefixForce z σ 1 (small z σ) 15‖ ≤ 1 := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith [zEvent_mem_slab.2]⟩
  obtain ⟨hl, hn, he⟩ := coarse_weights a b
  have ha : (87/100 : ℝ) ≤ legA z := by
    apply (Real.le_sqrt (by norm_num) (by linarith [hz.2])).2
    have hh := zEvent_spec.1.2
    norm_num [zEventHi] at hh
    nlinarith only [b, hh]
  have hb : legB z ≤ (491/1000 : ℝ) := by
    apply (Real.sqrt_le_iff).2
    have hh := zEvent_spec.1.2
    norm_num [zEventHi] at hh
    exact ⟨by norm_num, by linarith only [b, hh]⟩
  have ha0 : 0 ≤ legA z := Real.sqrt_nonneg _
  have hb0 : 0 ≤ legB z := Real.sqrt_nonneg _
  have hsin : 0 ≤ Real.sin σ ∧ Real.sin σ ≤ 1/100 := by
    refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_gt_three]), ?_⟩
    have hh := Real.abs_sin_le_abs (x := σ)
    rw [abs_of_nonneg hs.1] at hh
    exact (le_abs_self _).trans (hh.trans hs.2)
  have hcos : 0 ≤ Real.cos σ := by
    have hh := Real.one_sub_sq_div_two_le_cos (x := σ)
    nlinarith only [hh, hs.1, hs.2, mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  have hN : 0 ≤ nu z (yRoot z) + 29/20*σ := by linarith only [hn.1, hs.1]
  have hNu : nu z (yRoot z) + 29/20*σ ≤ (575/1000 : ℝ) + 29/20*σ := by linarith only [hn.2]
  have hNu' : nu z (yRoot z) + 29/20*σ ≤ 59/100 := by linarith only [hNu, hs.2]
  have hprod0 : 0 ≤ legB z * Real.sin σ * (nu z (yRoot z) + 29/20*σ) :=
    mul_nonneg (mul_nonneg hb0 hsin.1) hN
  have hprod1 : legB z * Real.sin σ * (nu z (yRoot z) + 29/20*σ) ≤ 1/100 := by
    calc
      _ ≤ ((491/1000 : ℝ) * (1/100)) * (59/100) :=
        mul_le_mul (mul_le_mul hb hsin.2 hsin.1 (by norm_num)) hNu'
          hN (by norm_num)
      _ ≤ _ := by norm_num
  have hx0 : 0 ≤ lam1 z (yRoot z) + (77/100 - 3/2 * legA z)*σ -
          legB z * Real.sin σ * (nu z (yRoot z) + 29/20*σ) := by
    have hl2 := lam2_nonpos_below a b
    have ha1 : legA z ≤ 1 := by
      apply (Real.sqrt_le_iff).2
      exact ⟨by norm_num, by linarith only [hz.1]⟩
    have hA := mul_le_mul_of_nonneg_right ha1 hs.1
    linarith only [hl.1, hl2, hs.1, hs.2, hA, hprod1]
  have hx1 : lam1 z (yRoot z) + (77/100 - 3/2 * legA z)*σ -
          legB z * Real.sin σ * (nu z (yRoot z) + 29/20*σ) ≤ 9584/10000 - 53/100*σ := by
    have hh := mul_le_mul_of_nonneg_right ha hs.1
    linarith only [h, hh, hprod0, hs.1]
  have hy0 : 0 ≤ legB z * Real.cos σ * (nu z (yRoot z) + 29/20*σ) :=
    mul_nonneg (mul_nonneg hb0 hcos) hN
  have hy1 : legB z * Real.cos σ * (nu z (yRoot z) + 29/20*σ) ≤ 2825/10000 + 725/1000*σ := by
    have hh : legB z * Real.cos σ ≤ (491/1000 : ℝ) := by
      calc
        _ ≤ (491/1000 : ℝ) * 1 := mul_le_mul hb (Real.cos_le_one _) hcos (by norm_num)
        _ = _ := by ring
    have ht := mul_le_mul hh hNu hN (by norm_num : (0:ℝ) ≤ 491/1000)
    nlinarith only [ht, hs.1]
  have hx2 := (sq_le_sq₀ hx0 (by linarith only [hx0, hx1] : 0 ≤ (9584/10000 : ℝ)-53/100*σ)).2 hx1
  have hy2 := (sq_le_sq₀ hy0 (by linarith only [hy0, hy1] : 0 ≤ (2825/10000 : ℝ)+725/1000*σ)).2 hy1
  have hsq : σ^2 ≤ (1/100 : ℝ)*σ := by
    nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  rw [fifteen_identity hz]
  have hh : ‖(⟨lam1 z (yRoot z) + (77/100 - 3/2 * legA z)*σ -
          legB z * Real.sin σ * (nu z (yRoot z) + 29/20*σ),
        legB z * Real.cos σ * (nu z (yRoot z) + 29/20*σ)⟩ : ℂ)‖ ^ 2 =
      (lam1 z (yRoot z) + (77/100 - 3/2 * legA z)*σ -
          legB z * Real.sin σ * (nu z (yRoot z) + 29/20*σ))^2 +
        (legB z * Real.cos σ * (nu z (yRoot z) + 29/20*σ))^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith only [hh, hx2, hy2, hsq, hs.1, norm_nonneg
    (⟨lam1 z (yRoot z) + (77/100 - 3/2 * legA z)*σ -
          legB z * Real.sin σ * (nu z (yRoot z) + 29/20*σ),
        legB z * Real.cos σ * (nu z (yRoot z) + 29/20*σ)⟩ : ℂ)]

end Bellman.RightPilot
