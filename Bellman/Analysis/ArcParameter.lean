import Bellman.Analysis.Reparam
import Bellman.Triangle.FirstContact

open Set Bellman.SO2 Bellman.General
noncomputable section
namespace Bellman.Analysis

/-- Every rectifiable competitor factors through its continuous cumulative
length, with no inverse regularity or injectivity assumption. The extension
to the real line retains the length on the original interval. -/
theorem arc_parameter (γ : Curve) (hr : Rectifiable γ) :
    let L := (length γ).toReal
    Continuous (initial γ) ∧ Monotone (initial γ) ∧ range (initial γ) = Icc 0 L ∧
    ∃ P : ℝ → ℂ, LipschitzWith 1 P ∧ P ∘ initial γ = ⇑γ ∧
      P '' Icc 0 L = range γ ∧ eVariationOn P (Icc 0 L) = ENNReal.ofReal L := by
  let L := (length γ).toReal
  have hc : Continuous (initial γ) := continuous_initial γ hr
  have hm : Monotone (initial γ) := by
    intro x y h
    rw [← initial_variation_add hr h]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hi : range (initial γ) = Icc 0 L := by
    apply Subset.antisymm
    · rintro _ ⟨u,rfl⟩
      exact ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono hr (eVariationOn.mono _ (subset_univ _))⟩
    · have h := isPreconnected_univ.intermediate_value
        (mem_univ (0 : unitInterval)) (mem_univ (1 : unitInterval)) hc.continuousOn
      rw [initial_zero,initial_one,image_univ] at h
      exact h
  let t := Function.invFun (initial γ)
  have right (x : Icc 0 L) : initial γ (t x) = x := Function.invFun_eq
    (show (x : ℝ) ∈ range (initial γ) by rw [hi]; exact x.property)
  let p := fun x : Icc 0 L => γ (t x)
  have lip : LipschitzWith 1 p := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := initial_dist hr (t x) (t y)
    rw [right x,right y] at h
    simpa only [NNReal.coe_one,one_mul] using h
  obtain ⟨P,hP,eq,_⟩ := extend_interval (show 0 ≤ L from ENNReal.toReal_nonneg) p lip
  have factor : P ∘ initial γ = ⇑γ := by
    funext u
    let x : Icc 0 L := ⟨initial γ u,by rw [← hi]; exact mem_range_self _⟩
    have b := initial_dist hr (t x) u
    rw [right x,show x.val = initial γ u from rfl,sub_self,abs_zero] at b
    exact (eq x).trans (dist_eq_zero.mp (b.antisymm dist_nonneg))
  refine ⟨hc,hm,hi,P,hP,factor,?_,?_⟩
  · rw [← hi,← range_comp,factor]
  · have hv := eVariationOn.comp_eq_of_monotoneOn P (initial γ) (hm.monotoneOn (s := univ))
    rw [image_univ,hi,factor] at hv
    rw [← hv,ENNReal.ofReal_toReal hr]
    rfl

end Bellman.Analysis
