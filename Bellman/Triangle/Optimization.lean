import Bellman.Triangle.Maximum
import Bellman.Triangle.Scale
open Set Bellman.SO2 Bellman.Analysis
open scoped ENNReal
noncomputable section
namespace Bellman.General

theorem scale_real (γ : Curve) {c : ℝ} (hc : 0 < c) :
    (length (scale c γ)).toReal = c*(length γ).toReal := by
  rw [scale_length γ hc,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le]

theorem homogeneous_bound (f : Set ℂ → ℝ) (d : ℝ)
    (hom : ∀ γ : Curve, ∀ c : ℝ, 0 < c → f (range (scale c γ)) = c*f (range γ))
    (unit : ∀ γ : Curve, length γ ≤ 1 → f (range γ) ≤ d)
    (γ : Curve) (hγ : Rectifiable γ) : f (range γ) ≤ (length γ).toReal*d := by
  have aux (r : ℝ) (hr : 0 < r) (hl : (length γ).toReal ≤ r) :
      f (range γ) ≤ r*d := by
    have a := inv_pos.mpr hr
    have b : length (scale r⁻¹ γ) ≤ 1 := by
      rw [← ENNReal.toReal_le_toReal (scale_rect hγ a) ENNReal.one_ne_top,
        scale_real γ a,ENNReal.toReal_one,inv_mul_le_iff₀ hr,mul_one]
      exact hl
    have u := unit _ b
    rwa [hom γ _ a,inv_mul_le_iff₀ hr] at u
  rcases (ENNReal.toReal_nonneg (a := length γ)).eq_or_lt with h|h
  · rw [← h,zero_mul]
    by_contra! bad
    let r := f (range γ) / (|d|+1)
    have hr : 0 < r := div_pos bad (by positivity)
    have b := aux r hr (h ▸ hr.le)
    have a : r*(|d|+1) = f (range γ) := div_mul_cancel₀ _ (by positivity)
    exact (not_lt_of_ge b) (a ▸ (mul_lt_mul_of_pos_left (show d < |d|+1 by
      linarith [le_abs_self d]) hr))
  · exact aux _ h le_rfl

theorem normalized_rect {γ : Curve} (h : γ ∈ normalized) : Rectifiable γ :=
  ne_of_lt (lt_of_le_of_lt (normalized_length h) ENNReal.one_lt_top)

theorem normalized_real {γ : Curve} (h : γ ∈ normalized) : (length γ).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (normalized_length h)

namespace Forest
variable (T : Forest)
theorem translate_score (γ : Curve) (t : ℂ) :
    T.m ((fun p => p+t) '' range γ) = T.m (range γ) := by
  simpa only [one_smul,one_mul] using
    T.similarity (isCompact_range γ.continuous) (range_nonempty _) (q := 1) norm_one t
      (c := 1) zero_le_one

theorem ratio_of_unit (unit : ∀ γ : Curve, length γ ≤ 1 → T.m (range γ) ≤ T.D)
    (γ : Curve) (h : Rectifiable γ) : T.m (range γ) ≤ (length γ).toReal*T.D :=
  homogeneous_bound T.m T.D (fun η _ a => T.scale_score η a.le) unit γ h

theorem attained_of_unit (unit : ∀ γ : Curve, length γ ≤ 1 → T.m (range γ) ≤ T.D) :
    0 < T.D ∧ T.E = T.R/T.D ∧
    ∃ γ : Curve, Rectifiable γ ∧ T.escapes (range γ) ∧ (length γ).toReal = T.E := by
  have dp : 0 < T.D := by
    refine T.positive_segment.trans_le (unit _ ?_)
    rw [length_segmentPath,sub_zero,norm_one,ENNReal.ofReal_one]
  have b : T.R/T.D ≤ T.E := by
    apply le_csInf T.feasible
    rintro _ ⟨γ,h,he,rfl⟩
    rw [div_le_iff₀ dp]
    exact ((T.criterion (isCompact_range γ.continuous) (range_nonempty _)).mp he).trans
      (T.ratio_of_unit unit γ h)
  obtain ⟨η,hη,eq,_⟩ := T.maximum
  obtain ⟨hr,he,hl⟩ := T.candidate η (normalized_rect hη) (eq.symm ▸ dp)
  have u := csInf_le T.bounded (show _ ∈ T.lengths from ⟨_,hr,he,hl⟩)
  rw [eq] at u
  have a : T.R*(length η).toReal/T.D ≤ T.R/T.D :=
    div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left (normalized_real hη) T.pos.le) dp.le
  have val := le_antisymm (u.trans a) b
  refine ⟨dp,val,_,hr,he,hl.trans ?_⟩
  rw [eq]
  exact le_antisymm (a.trans b) u
end Forest
end Bellman.General
