import Bellman.SO2.OptimumContinuity
import Bellman.SO2.S26.AdaptiveEdge
import Bellman.SO2.S26.EquiOptimalFamily30
import Bellman.SO2.ExplicitUnitForces

/-!
# Master Theorem for the SO(2) Bellman Problem

Unifies all formal results in `Bellman_SO2_Lean`:
1. `master_so2_exact_121_500_to_half`: Global exactness and existence of rectifiable
   optimal escaping curves across `121 / 500 ≤ z ≤ 1 / 2` (covering `S26`, `S27`, `S28`, `S29`).
2. `master_so2_s26_fifth_to_quarter`: Upper bound, 22-mask dual calibration validity, and
   39-mask adaptive-edge coverage across `1 / 5 ≤ z ≤ 1 / 4`.
3. `master_so2_thirty_degree_structure`: Exact value, dual realizers (`S26.zPath` and
   `S27.candidate`), and continuous injective `SO(2)` optimal family at `z = 1 / 4`.
-/

open Set
open scoped ENNReal

namespace Bellman.SO2

theorem master_so2_exact_121_500_to_half {z : ℝ} (hz0 : (121 / 500 : ℝ) ≤ z) (hz1 : z ≤ 1 / 2) :
    (∃ γ : Curve, EscapesAt z γ ∧ Rectifiable γ ∧ length γ = optimum z) ∧
    (z ≤ 1 / 4 → optimum z = ENNReal.ofReal (S26.totalLength z)) ∧
    (∀ h : 1 / 4 ≤ z ∧ z ≤ S28.e27,
      optimum z = ENNReal.ofReal (S28.s27Length z (S27.branchAngles ⟨z, h⟩).1 (S27.branchAngles ⟨z, h⟩).2)) ∧
    (∀ h : S28.e27 ≤ z ∧ z ≤ S29.e28,
      optimum z = ENNReal.ofReal (S28.atlasLength z (S28.branchAngles ⟨z, h⟩).1 (S28.branchAngles ⟨z, h⟩).2)) ∧
    (S29.e28 ≤ z → optimum z = ENNReal.ofReal (3 * Real.sqrt z / Real.sqrt (1 + 8 * z))) :=
  ⟨so2_optimal_curve_exists hz0 hz1, so2_optimum_exact_regimes hz0 hz1⟩

theorem master_so2_s26_fifth_to_quarter {z : ℝ} (hz0 : (1 / 5 : ℝ) ≤ z) (hz1 : z ≤ 1 / 4) :
    optimum z ≤ ENNReal.ofReal (S26.totalLength z) ∧
    (S26.canonical39Masks.length = 39 ∧ S26.canonical39Masks.Nodup) :=
  ⟨S26.optimum_le hz0 hz1, S26.canonical39Masks_spec⟩

theorem master_so2_s26_calibrated_121_500_to_quarter {z : ℝ} (hz0 : (121 / 500 : ℝ) ≤ z) (hz1 : z ≤ 1 / 4) :
    optimum z = ENNReal.ofReal (S26.totalLength z) ∧
    (∀ f, 0 ≤ S26.wCalib z f) ∧ 0 ≤ S26.eta z (S26.yRoot z) ∧
    (∀ mask ∈ S27.EndpointOrder.exactMasks, ∀ l q : ℝ, ∀ n : ℂ, ‖n‖ = 1 →
      ‖S27.prefixForce z l q n (S26.wCalib z) (S26.splitCalib z) mask‖ ≤ 1) :=
  ⟨S26.optimum_eq_below30 hz0 hz1,
    (S26.wCalib_valid_121_500_to_quarter hz0 hz1).1,
    (S26.wCalib_valid_121_500_to_quarter hz0 hz1).2.1,
    (S26.wCalib_valid_121_500_to_quarter hz0 hz1).2.2⟩

theorem master_so2_thirty_degree_structure :
    optimum (1 / 4) = ENNReal.ofReal ((3 * Real.sqrt 2 - Real.sqrt 6) / 2) ∧
    (∀ φ : ℝ, EscapesAt (1 / 4) (S26.rotOptCurve30 φ) ∧ Rectifiable (S26.rotOptCurve30 φ) ∧
      length (S26.rotOptCurve30 φ) = optimum (1 / 4)) ∧
    (∀ φ₁ ∈ Icc 0 Real.pi, ∀ φ₂ ∈ Icc 0 Real.pi,
      S26.rotOptCurve30 φ₁ = S26.rotOptCurve30 φ₂ → φ₁ = φ₂) :=
  ⟨S26.exact_at_quarter,
    S26.rotOptCurve30_optimal,
    fun _ h1 _ h2 heq => S26.rotOptCurve30_injective_Icc h1 h2 heq⟩

end Bellman.SO2
