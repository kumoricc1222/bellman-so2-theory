import Bellman.Specialization.Transfer
import Bellman.SO2.S29.Solution

open Set Bellman.SO2 Bellman.Specialization
open scoped ENNReal

noncomputable section
namespace Bellman.RightPilot

theorem exists_old_optimal {z : ℝ} (hz : 0 < z) (hu : z ≤ 1/2) :
    ∃ γ : Curve, EscapesAt z γ ∧ Rectifiable γ ∧ length γ = optimum z := by
  obtain ⟨γ, hr, he, hl⟩ := (triangle z hz hu).existence.2.2
  have he' : EscapesAt z γ := (compatible z hz hu γ).mp he
  refine ⟨γ, he', hr, le_antisymm ?_ (sInf_le ⟨γ, he', hr, rfl⟩)⟩
  apply le_sInf
  rintro _ ⟨η, heη, hrη, rfl⟩
  have hle : value z ≤ (length η).toReal := by
    rw [value_infimum hz hu]
    apply csInf_le
    · exact ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
    · exact ⟨η, hrη, heη, rfl⟩
  have hl' : (length γ).toReal = value z := by
    rw [value, dif_pos (show 0 < z ∧ z ≤ 1/2 from ⟨hz,hu⟩)]
    exact hl
  rw [← ENNReal.ofReal_toReal hr, ← ENNReal.ofReal_toReal hrη]
  exact ENNReal.ofReal_le_ofReal (hl'.le.trans hle)

theorem value_eq_optimum_toReal {z : ℝ} (hz : 0 < z) (hu : z ≤ 1/2) :
    value z = (optimum z).toReal := by
  obtain ⟨γ, he, hr, hl⟩ := exists_old_optimal hz hu
  rw [value_infimum hz hu]
  apply le_antisymm
  · apply csInf_le
    · exact ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
    · exact ⟨γ, hr, he, congrArg ENNReal.toReal hl⟩
  · apply le_csInf
    · exact ⟨_, γ, hr, he, rfl⟩
    · rintro _ ⟨η, hη, heη, rfl⟩
      exact ENNReal.toReal_mono hη (sInf_le ⟨η, heη, hη, rfl⟩)

theorem optimal_curve {z : ℝ} (hz : 0 < z) (hu : z ≤ 1/2) :
    ∃ γ : Curve, Rectifiable γ ∧ EscapesAt z γ ∧
      (length γ).toReal = value z ∧
      ∀ η : Curve, Rectifiable η → EscapesAt z η → length γ ≤ length η := by
  obtain ⟨γ, he, hr, hl⟩ := exists_old_optimal hz hu
  refine ⟨γ, hr, he, ?_, ?_⟩
  · rw [hl, value_eq_optimum_toReal hz hu]
  · intro η hη heη
    rw [hl]
    exact sInf_le ⟨η, heη, hη, rfl⟩

end Bellman.RightPilot
