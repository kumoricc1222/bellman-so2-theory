import Bellman.RightPilot.Arc24.Candidate
import Bellman.RightPilot.Arc24.OtherDisk
import Bellman.RightPilot.Arc25.SupportChain

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Tail
open Arc25
noncomputable section

def starts (z : ℝ) : Fin 2 → ℝ := ![Joined.s z,gamma25]
def ends (z : ℝ) : Fin 2 → ℝ := ![gamma25,Joined.r z]
def phase (z : ℝ) (k : ℕ) (d : Fin 2) (i : Fin (k+1)) :=
  meshMidpoint (starts z d) (ends z d) k i.val


theorem radius21 {z : ℝ} (hz : z ∈ Band.interval) :
    gamma25 < Joined.r z ∧ Joined.r z ≤ 17/100 := by
  rw [Joined.r, Joined.of_right hz]
  have h := (Band.domain.mp (Band.spec hz).1).2.1
  unfold gamma25
  constructor <;> linarith only [h.1,h.2]

private theorem small_end {z R : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : R ∈ Icc (0:ℝ) (1/4)) :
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
  have hu : R^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀ hr.1 hr.2 _
  have hm := mul_le_mul hq hu (sq_nonneg _) zero_le_one
  refine ⟨hs.1,?_⟩
  unfold gamma25
  rcases hs.1.eq_or_lt with e|e
  · rw [← e]; norm_num
  have he := Real.sin_gt_sub_cube e (hs.2.trans hR.2)
  have hc := pow_le_pow_left₀ hs.1 (hs.2.trans hr.2) 3
  nlinarith only [he,hc,h,ht,hm]


theorem window {z : ℝ} (hz : z ∈ Joined.interval) :
    0 ≤ Joined.s z ∧ Joined.s z < gamma25 ∧ gamma25 < Joined.r z := by
  obtain ⟨a,b⟩ := small_end (Joined.ranges hz).1 (OtherDisk.selected_short hz)
  refine ⟨a,b,?_⟩
  rcases le_total (21/100) z with h|h
  · exact (radius21 (z := z) ⟨h,hz.2⟩).1
  have hl : z ∈ Left.interval := ⟨hz.1,h⟩
  rw [Joined.r,Joined.of_left hl,gamma25]
  have hm := ((Cell.domain_coords (Left.parameter.mpr hl)).mp (Left.spec hl).1).2.2.1
  rw [GridInterval.contains_iff] at hm
  norm_num [Left.cell,GridInterval.scale] at hm
  linarith only [hm.1]

end
end Bellman.RightPilot.Arc24.Tail
