import Bellman.RightPilot.LargeBox
import Bellman.RightPilot.Weights
import Bellman.RightPilot.RefinedMass
import Bellman.RightPilot.ColumnIdentity

open Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.RefinedLarge

theorem valid_of_bounds {z σ : ℝ} (a : 119/500 ≤ z) (b : z ≤ 6/25)
    (w : Fin 5 → ℚ) (al : ℚ)
    (ha : (al : ℝ) ≤ legA z)
    (hw : ∀ i, 0 ≤ w i)
    (hm : 20966/10000 ≤ w 0 + w 1 + w 2)
    (h1 : w 3 ≤ w 0 + al * w 2) (h2 : w 4 ≤ al * w 1)
    (hn : ∀ m ∈ canonical39Masks,
      ‖∑ i : Fin 5, (w i : ℝ) • columns z σ m i‖ ≤ 1) :
    ValidWeights z σ (fun i => (w i : ℝ)) := by
  have hz : z ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
  have hw' (i : Fin 5) : (0 : ℝ) ≤ w i := by exact_mod_cast hw i
  have hm' : (20966/10000 : ℝ) ≤ (w 0 : ℝ) + w 1 + w 2 := by
    have h : (((20966/10000 : ℚ)) : ℝ) ≤ ((w 0 + w 1 + w 2 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hm
    push_cast at h
    exact h
  have h1' : (w 3 : ℝ) ≤ w 0 + (al : ℝ) * w 2 := by exact_mod_cast h1
  have h2' : (w 4 : ℝ) ≤ (al : ℝ) * w 1 := by exact_mod_cast h2
  refine ⟨hw', h1'.trans (add_le_add_left (mul_le_mul_of_nonneg_right ha (hw' 2)) _),
    h2'.trans (mul_le_mul_of_nonneg_right ha (hw' 1)),
    (Refined.mass_cap a b).1.trans ((Refined.mass_cap a b).2.trans hm'), ?_⟩
  intro m hm
  rw [prefix_columns hz]
  exact hn m hm

end Bellman.RightPilot.RefinedLarge

