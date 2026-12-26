import Bellman.RightPilot.Arc25.Advance
import Bellman.RightPilot.Arc25.Checked
import Bellman.RightPilot.Arc25.SharedProfiles
import Bellman.RightPilot.Arc25.AngleError
import Bellman.RightPilot.Arc25.RootSlopeCheck

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Atlas
open Comparison RootSlope

private theorem selected_zero {c : Cell} (hc : c ∈ cells) {z : ℝ} (hz : c.Z.Contains z) :
    selected z ∈ c.domain ∧ system z (selected z) = 0 := by
  obtain ⟨h,hr⟩ := selected_mem hc hz
  have hx : selected z ∈ c.domain := (Cell.domain_coords hz).mpr h
  obtain ⟨a,b⟩ := (checked_runs c hc).1.range hz hx
  exact ⟨hx,(scalar_iff a b).mpr hr⟩

private theorem arc_growth {c : Cell} {Q : Cell.Preconditioner}
    (hc : c ∈ cells) (hQ : slopeCheck c Q = some true) (hs : speedCheck c = some true)
    {z w : ℝ} (hz : c.Z.Contains z) (hw : c.Z.Contains w)
    (lo : 237/1000 ≤ z) (h : z < w) (hi : w ≤ 119/500) :
    41/100*(w-z) ≤ arcLength w - arcLength z := by
  obtain ⟨hx,hx'⟩ := selected_zero hc hz
  obtain ⟨hy,hy'⟩ := selected_zero hc hw
  have hv := same_cell hQ hw hz hy hx hy' hx'
  have hp := sub_pos.mpr h
  have h₀ := hv 0
  have h₁ := hv 1
  have h₂ := hv 2
  change |selected w 0 - selected z 0| ≤ ((1:ℚ):ℝ) * |w-z| at h₀
  change |selected w 1 - selected z 1| ≤ ((2:ℚ):ℝ) * |w-z| at h₁
  change |selected w 2 - selected z 2| ≤ ((17/5:ℚ):ℝ) * |w-z| at h₂
  norm_num [abs_of_pos hp] at h₀ h₁ h₂
  obtain ⟨hl,hd⟩ := speed_result (checked_runs c hc).1 hs h (selected_mem hc hz).1
    (selected_mem hc hw).1 h₀ h₁ h₂
  have he := selected_window lo (h.le.trans hi)
  have hf := selected_window (lo.trans h.le) hi
  have hb := weighted_angle_error (s := endAngle z (selected z 2)) (t := endAngle w (selected w 2))
    lo h.le hi ⟨he.1,he.2.1.le⟩ ⟨hf.1,hf.2.1.le⟩ (by rw [abs_sub_comm]; exact hd)
  unfold corrected at hl
  unfold arcLength
  linarith only [hl,(abs_le.mp hb).2]

private theorem glue {f : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d)
    (L : MonotoneOn f (Icc a b)) (R : MonotoneOn f (Icc b d)) :
    MonotoneOn f (Icc a d) := by
  intro x hx y hy h
  rcases le_total y b with h₁|h₁
  · exact L ⟨hx.1,h.trans h₁⟩ ⟨hy.1,h₁⟩ h
  rcases le_total x b with h₂|h₂
  · exact (L ⟨hx.1,h₂⟩ ⟨hab,le_rfl⟩ h₂).trans (R ⟨le_rfl,hbd⟩ ⟨h₁,hy.2⟩ h₁)
  · exact R ⟨h₂,hx.2⟩ ⟨h₁,hy.2⟩ h

private theorem band_growth {c : Cell} {Q : Cell.Preconditioner}
    (hc : c ∈ cells) (hQ : slopeCheck c Q = some true) (hs : speedCheck c = some true)
    {a b : ℝ} (ha : 237/1000 ≤ a) (hb : b ≤ 119/500)
    (hsub : ∀ z ∈ Icc a b, c.Z.Contains z) :
    MonotoneOn (fun z => arcLength z - 41/100*z) (Icc a b) := by
  intro z hz w hw h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  have v := arc_growth hc hQ hs (hsub z hz) (hsub w hw) (ha.trans hz.1) h (hw.2.trans hb)
  dsimp
  linarith only [v]

/-- A one-sided secant bound across all three shared cells, including
pairs on opposite sides of either seam. -/
theorem arc_lower_secant {z w : ℝ} (lo : 237/1000 ≤ z) (h : z ≤ w) (hi : w ≤ 119/500) :
    41/100*(w-z) ≤ arcLength w - arcLength z := by
  have hm : MonotoneOn (fun t => arcLength t - 41/100*t) (Icc (237/1000 : ℝ) (119/500)) := by
    apply glue (b := 9481/40000) (by norm_num) (by norm_num)
    · apply band_growth (by simp [cells] : cell138 ∈ cells) slope138 speed138 le_rfl (by norm_num)
      intro t ht
      rw [GridInterval.contains_iff]
      norm_num [cell138,GridInterval.scale]
      constructor <;> linarith only [ht.1,ht.2]
    apply glue (b := 9501/40000) (by norm_num) (by norm_num)
    · apply band_growth (by simp [cells] : cell139 ∈ cells) slope139 speed139 (by norm_num) (by norm_num)
      intro t ht
      rw [GridInterval.contains_iff]
      norm_num [cell139,GridInterval.scale]
      constructor <;> linarith only [ht.1,ht.2]
    · apply band_growth (by simp [cells] : cell140 ∈ cells) slope140 speed140 (by norm_num) le_rfl
      intro t ht
      rw [GridInterval.contains_iff]
      norm_num [cell140,GridInterval.scale]
      constructor <;> linarith only [ht.1,ht.2]
  have he := hm (show z ∈ Icc (237/1000:ℝ) (119/500) from ⟨lo,h.trans hi⟩)
    (show w ∈ Icc (237/1000:ℝ) (119/500) from ⟨lo.trans h,hi⟩) h
  dsimp at he
  linarith only [he]

end Bellman.RightPilot.Arc25.Atlas
