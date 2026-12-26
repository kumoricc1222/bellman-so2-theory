import Bellman.RightPilot.Weights

open Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot

/-- A moving calibration at a prescribed dimensionless mass. The cut
conditions are independent of which candidate realizes the target. -/
structure ValidFor (z σ M : ℝ) (w : Fin 5 → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  first : w 3 ≤ w 0 + legA z * w 2
  second : w 4 ≤ legA z * w 1
  mass : M ≤ w 0 + w 1 + w 2
  masks : ∀ m ∈ canonical39Masks, ‖aePrefixForce z σ 1 w m‖ ≤ 1

theorem ValidWeights.at_mass {z σ M : ℝ} {w : Fin 5 → ℝ}
    (hw : ValidWeights z σ w) (hm : M ≤ s26Mass z) : ValidFor z σ M w :=
  ⟨hw.nonneg,hw.first,hw.second,hm.trans hw.mass,hw.masks⟩

end Bellman.RightPilot
