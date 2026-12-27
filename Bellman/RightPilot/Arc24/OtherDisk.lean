import Bellman.RightPilot.Arc24.NormalDisk
import Bellman.RightPilot.Arc25.ProfileBox

open Set Bellman.SO2 Bellman.RightPilot.Arc25
namespace Bellman.RightPilot.Arc24.OtherDisk
noncomputable section

/-- The first continuous cumulative profile, before the middle-source window. -/
theorem x_bound {t s r δ : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ 1/4)
    (hd : δ ∈ Icc s r) : ‖xProfile t r s δ‖ ≤ 1 := by
  have hrpi : r ≤ Real.pi := by linarith only [hr, Real.pi_gt_three]
  have hcos : Real.cos r ≤ Real.cos s :=
    Real.cos_le_cos_of_nonneg_of_le_pi hs hrpi hsr
  have hcr : 1/2 ≤ Real.cos r := by
    have h := Real.one_sub_sq_div_two_le_cos (x := r)
    nlinarith only [h,hs,hsr,hr]
  have hsr' := Real.sin_le (hs.trans hsr)
  have hsin : 0 ≤ Real.sin s := Real.sin_nonneg_of_mem_Icc
    ⟨hs,hsr.trans hrpi⟩
  have htr : t * Real.sin r ≤ 1/4 := by
    have hsn := Real.sin_nonneg_of_mem_Icc ⟨hs.trans hsr,hrpi⟩
    calc
      t * Real.sin r ≤ 1 * Real.sin r := mul_le_mul_of_nonneg_right ht' hsn
      _ ≤ 1/4 := by linarith only [hsr',hr]
  apply xProfile_bound ht hs (by linarith only [hr, Real.pi_gt_three]) hd.1 hd.2
  · simp only [u,cis_re,cis_im,Real.cos_neg,Real.sin_neg,Complex.sub_re,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im]
    linarith only [hcos,hcr,htr]
  · simp only [u,cis_re,cis_im,Real.cos_neg,Real.sin_neg,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im]
    nlinarith only [hsin,ht,hcr,mul_nonneg ht (show 0 ≤ Real.cos r by linarith only [hcr])]

theorem selected_short {z : ℝ} (hz : z ∈ Arc24.Joined.interval) :
    Arc24.Joined.selected z 1 ∈ Icc (0:ℝ) (1/4) := by
  by_cases h : z ≤ 21/100
  · have hl : z ∈ Arc24.Left.interval := ⟨hz.1,h⟩
    rw [Arc24.Joined.of_left hl]
    have hh := (Cell.domain_iff.mp (Arc24.Left.spec hl).1) 1
    change (Arc24.Left.cell.Q).Contains (Arc24.Left.selected z 1) at hh
    have hh' := GridInterval.contains_iff.mp hh
    norm_num [Arc24.Left.cell, GridInterval.scale] at hh'
    constructor <;> linarith only [hh'.1,hh'.2]
  · have hb : z ∈ Arc24.Band.interval := ⟨le_of_lt (lt_of_not_ge h),hz.2⟩
    rw [Arc24.Joined.of_right hb]
    have hh := (Arc24.Band.domain.mp (Arc24.Band.spec hb).1).2.1
    constructor <;> linarith only [hh.1,hh.2]

/-- Full first-window disk bound on the selected joined branch. -/
theorem joined_x {z δ : ℝ} (hz : z ∈ Arc24.Joined.interval)
    (hd : δ ∈ Icc (endAngle z (Arc24.Joined.selected z 1)) (Arc24.Joined.selected z 1)) :
    ‖xProfile (legB z / legA z) (Arc24.Joined.selected z 1) (endAngle z (Arc24.Joined.selected z 1)) δ‖ ≤ 1 := by
  have hz' : z ∈ Ioo (0:ℝ) (1/2) := by
    constructor <;> dsimp [Arc24.Joined.interval] at hz <;> linarith only [hz.1,hz.2]
  have hr := selected_short hz
  have hr' : Arc24.Joined.selected z 1 ∈ Icc (0:ℝ) 1 :=
    ⟨hr.1, hr.2.trans (by norm_num)⟩
  have he := (endAngle_spec hz' hr').2.2
  have ha := legA_pos (show z < 1 by linarith only [hz'.2])
  have hb : legB z ≤ legA z := by
    unfold legB legA
    exact Real.sqrt_le_sqrt (by linarith only [hz'.2])
  exact x_bound (div_nonneg (Real.sqrt_nonneg _) ha.le)
    ((div_le_one ha).mpr hb) he.1 he.2 hr.2 hd

/-- The unit-circle middle profile requires no root hypothesis. -/
theorem unit_u (δ : ℝ) : ‖u δ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [u,cis_re,cis_im,Real.cos_neg,Real.sin_neg]
  nlinarith only [Real.sin_sq_add_cos_sq δ]

end
end Bellman.RightPilot.Arc24.OtherDisk
