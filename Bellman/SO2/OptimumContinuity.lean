import Bellman
import Bellman.SO2.S26.Below30Exact
import Bellman.SO2.S26.Endpoint30

/-!
# Unified SO(2) Bellman Optimum & Regime Continuity (`121/500 ≤ z ≤ 1/2`)

Unifies the four exact regimes covering `z ∈ Icc (121 / 500 : ℝ) (1 / 2)`:
- `S26` (`121/500 ≤ z ≤ 1/4`): `S26.zPath z`
- `S27` (`1/4 ≤ z ≤ S28.e27`): `S27.candidate`
- `S28` (`S28.e27 ≤ z ≤ S29.e28`): `S28.candidate`
- `S29` (`S29.e28 ≤ z ≤ 1/2`): `S29.zPath z`

and proves existence of an explicit rectifiable optimal escaping curve for every
`z ∈ Icc (121 / 500 : ℝ) (1 / 2)` as well as exact agreement at the `z = 1 / 4`,
`z = S28.e27`, and `z = S29.e28` regime junctions.
-/

open Set
open scoped ENNReal

namespace Bellman.SO2

theorem so2_optimal_curve_exists {z : ℝ} (hz0 : (121 / 500 : ℝ) ≤ z) (hz1 : z ≤ 1 / 2) :
    ∃ γ : Curve, EscapesAt z γ ∧ Rectifiable γ ∧ length γ = optimum z := by
  by_cases h1 : z ≤ 1 / 4
  · obtain ⟨he, hr, hl⟩ := S26.zPath_optimal_below30 hz0 h1
    exact ⟨S26.zPath z, he, hr, hl⟩
  have hz14 : (1 / 4 : ℝ) ≤ z := (lt_of_not_ge h1).le
  by_cases h2 : z ≤ S28.e27
  · let z27 : Icc (1 / 4 : ℝ) S28.e27 := ⟨z, hz14, h2⟩
    exact ⟨S27.candidate z27, S27.candidate_escapes z27, S27.candidate_rectifiable z27,
      (S27.candidate_is_optimal z27).symm⟩
  have hze27 : S28.e27 ≤ z := (lt_of_not_ge h2).le
  by_cases h3 : z ≤ S29.e28
  · let z28 : Icc S28.e27 S29.e28 := ⟨z, hze27, h3⟩
    have hopt := S28.candidate_globally_optimal z28
    have hr : Rectifiable (S28.candidate z28) := by
      rw [Rectifiable, S28.length_candidate]
      exact ENNReal.ofReal_ne_top
    have hl : length (S28.candidate z28) = optimum z := by
      apply le_antisymm
      · exact le_sInf fun _ ⟨γ, hγe, hγr, hγl⟩ => hγl ▸ hopt.2 γ hγr hγe
      · exact sInf_le ⟨S28.candidate z28, hopt.1, hr, rfl⟩
    exact ⟨S28.candidate z28, hopt.1, hr, hl⟩
  · have hze28 : S29.e28 ≤ z := (lt_of_not_ge h3).le
    obtain ⟨he, hr, hl, _⟩ := S29.zPath_is_optimal hze28 hz1
    exact ⟨S29.zPath z, he, hr, hl⟩

theorem so2_optimum_exact_regimes {z : ℝ} (hz0 : (121 / 500 : ℝ) ≤ z) (hz1 : z ≤ 1 / 2) :
    (z ≤ 1 / 4 → optimum z = ENNReal.ofReal (S26.totalLength z)) ∧
    (∀ h : 1 / 4 ≤ z ∧ z ≤ S28.e27,
      optimum z = ENNReal.ofReal (S28.s27Length z (S27.branchAngles ⟨z, h⟩).1 (S27.branchAngles ⟨z, h⟩).2)) ∧
    (∀ h : S28.e27 ≤ z ∧ z ≤ S29.e28,
      optimum z = ENNReal.ofReal (S28.atlasLength z (S28.branchAngles ⟨z, h⟩).1 (S28.branchAngles ⟨z, h⟩).2)) ∧
    (S29.e28 ≤ z → optimum z = ENNReal.ofReal (3 * Real.sqrt z / Real.sqrt (1 + 8 * z))) := by
  refine ⟨fun h => S26.optimum_eq_below30 hz0 h,
    fun h => S27.exact ⟨z, h⟩,
    fun h => S28.exact_optimum ⟨z, h⟩,
    fun h => S29.exact h hz1⟩

theorem so2_junction_at_quarter :
    ENNReal.ofReal (S26.totalLength (1 / 4)) = optimum (1 / 4) ∧
      optimum (1 / 4) = ENNReal.ofReal ((3 * Real.sqrt 2 - Real.sqrt 6) / 2) :=
  ⟨(S26.optimum_eq_below30 (by norm_num) le_rfl).symm, S26.exact_at_quarter⟩

theorem so2_junction_at_e27 :
    optimum S28.e27 =
      ENNReal.ofReal (S28.s27Length S28.e27
        (S27.branchAngles ⟨S28.e27, by linarith only [S28.e27_spec.1.1], le_rfl⟩).1
        (S27.branchAngles ⟨S28.e27, by linarith only [S28.e27_spec.1.1], le_rfl⟩).2) ∧
    optimum S28.e27 =
      ENNReal.ofReal (S28.atlasLength S28.e27
        (S28.branchAngles ⟨S28.e27, le_rfl, S28.e27_lt_e28.le⟩).1
        (S28.branchAngles ⟨S28.e27, le_rfl, S28.e27_lt_e28.le⟩).2) :=
  ⟨S27.exact ⟨S28.e27, by linarith only [S28.e27_spec.1.1], le_rfl⟩,
   S28.exact_optimum ⟨S28.e27, le_rfl, S28.e27_lt_e28.le⟩⟩

theorem so2_junction_at_e28 :
    optimum S29.e28 =
      ENNReal.ofReal (S28.atlasLength S29.e28
        (S28.branchAngles ⟨S29.e28, S28.e27_lt_e28.le, le_rfl⟩).1
        (S28.branchAngles ⟨S29.e28, S28.e27_lt_e28.le, le_rfl⟩).2) ∧
    optimum S29.e28 = ENNReal.ofReal (3 * Real.sqrt S29.e28 / Real.sqrt (1 + 8 * S29.e28)) :=
  ⟨S28.exact_optimum ⟨S29.e28, S28.e27_lt_e28.le, le_rfl⟩,
   S29.exact le_rfl (by linarith only [S29.e28_spec.1.2])⟩

end Bellman.SO2
