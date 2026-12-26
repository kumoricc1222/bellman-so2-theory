import Bellman.SO2.Rotations
import Bellman.SO2.Triangle
import Bellman.SO2.S29.GlobalLower
import Bellman.SO2.S29.Upper

open scoped ENNReal
open Set

namespace Bellman.SO2

/-- The best length among all rectifiable escape curves. -/
noncomputable def optimum (z : ℝ) : ℝ≥0∞ :=
  sInf {l | ∃ γ : Curve, EscapesAt z γ ∧ Rectifiable γ ∧ length γ = l}

theorem escapesAt_iff_matrix_triangle {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (γ : Curve) :
    EscapesAt z γ ↔
      ∀ M : PlaneMatrix, M ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ → ∀ t : ℂ,
        ∃ p ∈ range γ, p ∉ (fun q => matrixAct M q + t) ''
          interior (convexHull ℝ (triangleVertices (legA z) (legB z))) := by
  unfold EscapesAt
  rw [escapes_iff_matrix_poses, triangleInterior_eq_convexHull_interior (legA_pos hz1) (legB_pos hz0)]

namespace S29

theorem optimum_le {z : ℝ} (hz0 : e28 ≤ z) (hz1 : z ≤ 1 / 2) :
    optimum z ≤ ENNReal.ofReal (3 * Real.sqrt z / Real.sqrt (1 + 8 * z)) :=
  sInf_le (upper_bound hz0 hz1)

/-- The optimum follows from the original cyclic contact premise as well. -/
theorem exact_of_polygon_contacts {z : ℝ} (hz0 : e28 ≤ z) (hz1 : z ≤ 1 / 2)
    (hgeom : HasPolygonContacts z) :
    optimum z = ENNReal.ofReal (3 * Real.sqrt z / Real.sqrt (1 + 8 * z)) := by
  apply le_antisymm (optimum_le hz0 hz1)
  apply le_sInf
  rintro l ⟨γ, he, hγ, rfl⟩
  have hz : 1 / 4 ≤ z := by linarith only [e28_spec.1.1, hz0]
  have h := curve_lower_of_polygon_contacts hz hz1 hgeom γ hγ he
  simpa only [segmentLength, legB, D, Q, mul_div_assoc] using h

/-- The exact SO(2) optimum on the closed S29 interval. -/
theorem exact {z : ℝ} (hz0 : e28 ≤ z) (hz1 : z ≤ 1 / 2) :
    optimum z = ENNReal.ofReal (3 * Real.sqrt z / Real.sqrt (1 + 8 * z)) := by
  apply le_antisymm (optimum_le hz0 hz1)
  apply le_sInf
  rintro l ⟨γ, he, hγ, rfl⟩
  have hz : 1 / 4 ≤ z := by linarith only [e28_spec.1.1, hz0]
  simpa only [segmentLength, legB, D, Q, mul_div_assoc] using curve_lower hz hz1 γ hγ he

/-- The atlas's three-segment path attains the optimum against every rectifiable escape curve. -/
theorem zPath_is_optimal {z : ℝ} (hz0 : e28 ≤ z) (hz1 : z ≤ 1 / 2) :
    EscapesAt z (zPath z) ∧ Rectifiable (zPath z) ∧
      length (zPath z) = optimum z ∧
      ∀ γ : Curve, EscapesAt z γ → Rectifiable γ → length (zPath z) ≤ length γ := by
  have hz : 1 / 4 ≤ z := by linarith only [e28_spec.1.1, hz0]
  have hlen := length_zPath (by linarith only [hz]) (by linarith only [hz1])
  refine ⟨zPath_escapes hz0 hz1, by rw [Rectifiable, hlen]; exact ENNReal.ofReal_ne_top,
    ?_, ?_⟩
  · rw [exact hz0 hz1, hlen]
    simp only [segmentLength, legB, D, Q, mul_div_assoc]
  · intro γ hEsc hγ
    rw [hlen]
    exact curve_lower hz hz1 γ hγ hEsc

end S29

end Bellman.SO2
