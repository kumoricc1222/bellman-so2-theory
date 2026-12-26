import Bellman.RightPilot.Arc25.Joined
import Bellman.RightPilot.Exact
import Bellman.SO2.S26.Upper

open Bellman.SO2 Bellman.SO2.S26 Bellman.Specialization
namespace Bellman.RightPilot.Arc25.Atlas

noncomputable def shorter (z : ℝ) : Curve :=
  if arcLength z ≤ totalLength z then arcPath z else zPath z

/-- Either path is a valid upper witness on the overlap, including ties. -/
theorem shorter_upper {z : ℝ} (lo : 1/5 ≤ z) (hi : z ≤ 119/500) :
    Rectifiable (shorter z) ∧ EscapesAt z (shorter z) ∧
      length (shorter z) = ENNReal.ofReal (min (arcLength z) (totalLength z)) ∧
      (length (shorter z)).toReal = min (arcLength z) (totalLength z) := by
  unfold shorter
  split
  · next h =>
    rw [min_eq_left h]
    exact selected_upper (by linarith only [lo]) hi
  · next h =>
    have hz : 0 < z := by linarith only [lo]
    have hu : z < 3/4 := by linarith only [hi]
    have hp : 0 ≤ totalLength z := by
      unfold totalLength
      exact add_nonneg (mul_nonneg (by norm_num) (A0_pos hz (by linarith only [hi]) _).le)
        (B0_pos hz hu _).le
    rw [min_eq_right (le_of_not_ge h)]
    have e := length_zPath hz hu
    exact ⟨by rw [Rectifiable,e]; exact ENNReal.ofReal_ne_top,
      zPath_escapes lo (by linarith only [hi]), e, by rw [e,ENNReal.toReal_ofReal hp]⟩

theorem value_le_min {z : ℝ} (lo : 1/5 ≤ z) (hi : z ≤ 119/500) :
    value z ≤ min (arcLength z) (totalLength z) := by
  obtain ⟨hr,he,_,hv⟩ := shorter_upper lo hi
  rw [value_eq_optimum_toReal (by linarith only [lo]) (by linarith only [hi]), ← hv]
  exact ENNReal.toReal_mono hr (sInf_le ⟨shorter z,he,hr,rfl⟩)

/-- The remaining obligation for the shared branch is the competing-path bound. -/
theorem solves_of_min_lower {z : ℝ} (lo : 1/5 ≤ z) (hi : z ≤ 119/500)
    (lower : ∀ γ : Curve, Rectifiable γ → EscapesAt z γ →
      min (arcLength z) (totalLength z) ≤ (length γ).toReal) :
    Solves z (shorter z) (min (arcLength z) (totalLength z)) := by
  obtain ⟨hr,he,hl,_⟩ := shorter_upper lo hi
  have h : length (shorter z) = optimum z := by
    refine le_antisymm (le_sInf ?_) (sInf_le ⟨shorter z,he,hr,rfl⟩)
    rintro _ ⟨γ,hγ,hrect,rfl⟩
    rw [hl]
    exact (ENNReal.ofReal_le_ofReal (lower γ hrect hγ)).trans (ENNReal.ofReal_toReal hrect).le
  exact of_attained (by linarith only [lo]) (by linarith only [hi]) he h (h.symm.trans hl)

end Bellman.RightPilot.Arc25.Atlas
