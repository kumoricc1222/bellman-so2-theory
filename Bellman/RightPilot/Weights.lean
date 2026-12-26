import Bellman.RightPilot.Adaptive

open Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot

/-- All obligations for one moving three-forest calibration, in the frame n=1. -/
structure ValidWeights (z σ : ℝ) (w : Fin 5 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  first : w 3 ≤ w 0 + legA z * w 2
  second : w 4 ≤ legA z * w 1
  mass : s26Mass z ≤ w 0 + w 1 + w 2
  masks : ∀ m ∈ canonical39Masks, ‖aePrefixForce z σ 1 w m‖ ≤ 1

theorem valid_small {z σ : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) (hs : 0 ≤ σ)
    (hw : ∀ i, 0 ≤ small z σ i)
    (hu : small z σ 3 ≤ small z σ 0 + legA z * small z σ 2)
    (hb : ∀ m ∈ canonical39Masks, ‖aePrefixForce z σ 1 (small z σ) m‖ ≤ 1) :
    ValidWeights z σ (small z σ) := by
  refine ⟨hw, hu, split_ok a b σ, ?_, hb⟩
  have hp := mul_pos (legA_pos (show z < 1 by linarith [zEvent_mem_slab.2]))
    (legB_pos (show 0 < z by linarith))
  unfold s26Mass
  rw [div_le_iff₀ hp, small_mass a b σ]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) hp.le)

end Bellman.RightPilot
