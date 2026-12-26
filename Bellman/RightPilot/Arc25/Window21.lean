import Bellman.RightPilot.Arc25.Gap

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap

/- A deliberately coarse bound, checked on every parent cell that
can meet the continuation. No choice between adjacent roots is needed. -/
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem continuation_radii :
    Atlas.cells.all (fun c => decide (c.Z.rational.hi < 21/100 ∨
      (7/100 < c.R.rational.lo ∧ c.R.rational.hi ≤ 17/100))) = true := by
  decide +kernel

theorem radius21 {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500) :
    gamma25 < r z ∧ r z ≤ 17/100 := by
  obtain ⟨⟨c,hc,hx⟩,_⟩ := Atlas.selected_spec (by linarith only [lo]) hi
  have h := of_decide_eq_true (List.all_eq_true.mp continuation_radii c hc)
  rcases h with hu|⟨hl,hu⟩
  · have h' : (c.Z.rational.hi : ℝ) < ((21/100:ℚ):ℝ) := by exact_mod_cast hu
    push_cast at h'
    exfalso
    linarith only [lo, hx.1.2, h']
  · have hl' : ((7/100:ℚ):ℝ) < (c.R.rational.lo:ℝ) := by exact_mod_cast hl
    have hu' : (c.R.rational.hi:ℝ) ≤ ((17/100:ℚ):ℝ) := by exact_mod_cast hu
    push_cast at hl' hu'
    exact ⟨hl'.trans_le hx.2.2.2.1, hx.2.2.2.2.trans hu'⟩

/-- The endpoint equation controls the first subwindow uniformly.
The estimate also applies to any other radius in this range. -/
theorem small_end {z R : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : R ∈ Icc (0:ℝ) (17/100)) :
    0 ≤ endAngle z R ∧ endAngle z R < gamma25 := by
  have hR : R ∈ Icc (0:ℝ) 1 := ⟨hr.1,by linarith only [hr.2]⟩
  have hs := (endAngle_spec hz hR).2.2
  have h := endpoint_equation hz hR
  simp only [u,cis_im,cis_re,Real.cos_neg,Real.sin_neg] at h
  have ha : 0 < legA z := legA_pos (by linarith only [hz.2])
  have hb : legB z ≤ legA z := Real.sqrt_le_sqrt (by linarith only [hz.2])
  have hq : legB z / legA z ≤ 1 := (div_le_iff₀ ha).mpr (by simpa using hb)
  have hl : 0 ≤ legB z / legA z := div_nonneg (legB_pos hz.1).le ha.le
  have ht := mul_le_mul_of_nonneg_left
    (sub_le_sub (Real.cos_le_one (endAngle z R)) (Real.one_sub_sq_div_two_le_cos (x := R))) hl
  have hu : R^2 ≤ (17/100:ℝ)^2 := pow_le_pow_left₀ hr.1 hr.2 _
  have hm := mul_le_mul hq hu (sq_nonneg _) zero_le_one
  refine ⟨hs.1,?_⟩
  unfold gamma25
  rcases hs.1.eq_or_lt with e|e
  · rw [← e]; norm_num
  have he := Real.sin_gt_sub_cube e (hs.2.trans hR.2)
  have hc := pow_le_pow_left₀ hs.1 (hs.2.trans hr.2) 3
  nlinarith only [he,hc,h,ht,hm]

theorem window21 {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500) :
    0 ≤ s z ∧ s z < gamma25 ∧ gamma25 < r z := by
  obtain ⟨hl,hu⟩ := radius21 lo hi
  have hs := small_end (z := z) ⟨by linarith only [lo],by linarith only [hi]⟩
    (R := r z) ⟨by unfold gamma25 at hl; linarith only [hl],hu⟩
  exact ⟨hs.1,hs.2,hl⟩

end Bellman.RightPilot.Arc25.Gap
