import Bellman.RightPilot.Arc24.Candidate
import Bellman.RightPilot.Arc24.OtherDisk

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Tail
open Arc25 Frame
noncomputable section

private theorem chi_bounds {z : ℝ} (hz : z ∈ Joined.interval) :
    Joined.χ z ∈ Icc (0:ℝ) (1/3) := by
  change Joined.selected z 0 ∈ _
  by_cases h : z ≤ 21/100
  · have hl : z ∈ Left.interval := ⟨hz.1,h⟩
    rw [Joined.of_left hl]
    have hh := (Cell.domain_iff.mp (Left.spec hl).1) 0
    change Left.cell.P.Contains (Left.selected z 0) at hh
    rw [GridInterval.contains_iff] at hh
    norm_num [Left.cell, GridInterval.scale] at hh
    constructor <;> linarith only [hh.1,hh.2]
  · have hr : z ∈ Band.interval := ⟨le_of_lt (lt_of_not_ge h),hz.2⟩
    rw [Joined.of_right hr]
    have hh := (Band.domain.mp (Band.spec hr).1).1
    constructor <;> linarith only [hh.1,hh.2]

/-- Nonnegativity of the four masses on the joined signed branch. -/
theorem signs {z : ℝ} (hz : z ∈ Joined.interval) :
    0 ≤ kappa (legB z / legA z) (u (Joined.r z)) (u (Joined.s z)) ∧
    0 ≤ price z (Joined.χ z) (Joined.r z) ∧
    0 ≤ atom z (Joined.χ z) ∧ 0 ≤ eta (U (Joined.χ z)) := by
  obtain ⟨hz',_⟩ := Joined.ranges hz
  have hr := OtherDisk.selected_short hz
  have hr' : Joined.r z ∈ Icc (0:ℝ) (1/4) := hr
  have hs : 0 ≤ Joined.s z ∧ Joined.s z ≤ Joined.r z :=
    (endAngle_spec hz' ⟨hr'.1, hr'.2.trans (by norm_num)⟩).2.2
  have hc := chi_bounds hz
  have ha : 0 < legA z := legA_pos (by linarith only [hz'.2])
  have hb : 1/3 ≤ legB z := by
    unfold legB
    have h := Real.sq_sqrt hz'.1.le
    have hn := Real.sqrt_nonneg z
    have hl : (1/9:ℝ) ≤ z := by dsimp [Joined.interval] at hz; linarith only [hz.1]
    nlinarith only [h,hn,hl]
  have ha' : legA z ≤ 1 := by
    unfold legA
    have h := Real.sq_sqrt (show 0 ≤ 1-z by linarith only [hz'.2])
    have hn := Real.sqrt_nonneg (1-z)
    nlinarith only [h,hn,hz'.1]
  have ht : 0 ≤ legB z / legA z := div_nonneg (Real.sqrt_nonneg _) ha.le
  have ht' : legB z / legA z ≤ 1 := by
    apply (div_le_one ha).mpr
    unfold legA legB
    exact Real.sqrt_le_sqrt (by linarith only [hz'.2])
  have hsin : 0 ≤ Real.sin (Joined.χ z) :=
    Real.sin_nonneg_of_mem_Icc ⟨hc.1, by linarith only [hc.2,Real.pi_gt_three]⟩
  have hnu : 0 ≤ nu (legB z) (U (Joined.χ z)) := by
    simpa only [nu,U,neg_neg] using div_nonneg hsin (by linarith only [hb])
  have hnu' : nu (legB z) (U (Joined.χ z)) ≤ 1 := by
    change -(-Real.sin (Joined.χ z)) / legB z ≤ 1
    apply (div_le_one (by linarith only [hb])).mpr
    linarith only [Real.sin_le hc.1,hc.2,hb]
  have heta : 3/4 ≤ eta (U (Joined.χ z)) := by
    change 3/4 ≤ -(-Real.cos (Joined.χ z))
    have hsq := mul_nonneg (show 0 ≤ (1/3:ℝ)-Joined.χ z by linarith only [hc.2])
      (show 0 ≤ (1/3:ℝ)+Joined.χ z by linarith only [hc.1])
    have := Real.one_sub_sq_div_two_le_cos (x := Joined.χ z)
    nlinarith only [hsq,this]
  have hk : 1/4 ≤ kappa (legB z / legA z) (u (Joined.r z)) (u (Joined.s z)) := by
    have hsq := mul_nonneg (show 0 ≤ (1/4:ℝ)-Joined.s z by linarith only [hs.2,hr'.2])
      (show 0 ≤ (1/4:ℝ)+Joined.s z by linarith only [hs.1])
    have hcos := Real.one_sub_sq_div_two_le_cos (x := Joined.s z)
    have hsr := Real.sin_le (show 0 ≤ Joined.r z from hr'.1)
    have hss := Real.sin_nonneg_of_mem_Icc
      (show Joined.s z ∈ Icc (0:ℝ) Real.pi from
        ⟨hs.1, by linarith only [hs.2,hr'.2,Real.pi_gt_three]⟩)
    have hprod := mul_le_mul_of_nonneg_left
      (show Real.sin (Joined.r z) - Real.sin (Joined.s z) ≤ 1/4 by
        linarith only [hsr,hss,hr'.2]) ht
    change 1/4 ≤ (u (Joined.s z)).re +
      (legB z / legA z) * ((u (Joined.r z)).im - (u (Joined.s z)).im)
    simp only [u,cis_re,cis_im,Real.cos_neg,Real.sin_neg]
    linarith only [hsq,hcos,hprod,ht']
  refine ⟨by linarith only [hk], ?_, hnu, by linarith only [heta]⟩
  change 0 ≤ kappa (legB z / legA z) (u (Joined.r z)) (u (Joined.s z)) +
    eta (U (Joined.χ z)) - legA z * nu (legB z) (U (Joined.χ z))
  have hm := mul_le_mul ha' hnu' hnu (by norm_num : (0:ℝ) ≤ 1)
  linarith only [hk,heta,hm]

end
end Bellman.RightPilot.Arc24.Tail
