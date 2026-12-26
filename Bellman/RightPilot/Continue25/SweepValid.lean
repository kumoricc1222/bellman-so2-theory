import Bellman.RightPilot.LargeBox
import Bellman.RightPilot.MovingWeights
import Bellman.RightPilot.ColumnIdentity

open Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Continue25
noncomputable section

theorem valid_of_bounds {z σ M : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (w : Fin 5 → ℚ) (al : ℚ) (ha : (al : ℝ) ≤ legA z)
    (hw : ∀ i, 0 ≤ w i) (hm : M ≤ (w 0 : ℝ) + w 1 + w 2)
    (h1 : w 3 ≤ w 0 + al * w 2) (h2 : w 4 ≤ al * w 1)
    (hn : ∀ m ∈ canonical39Masks,
      ‖∑ i : Fin 5, (w i : ℝ) • columns z σ m i‖ ≤ 1) :
    ValidFor z σ M (fun i => (w i : ℝ)) := by
  have hw' (i : Fin 5) : (0:ℝ) ≤ w i := by exact_mod_cast hw i
  have h1' : (w 3 : ℝ) ≤ w 0 + (al : ℝ) * w 2 := by exact_mod_cast h1
  have h2' : (w 4 : ℝ) ≤ (al : ℝ) * w 1 := by exact_mod_cast h2
  refine ⟨hw', h1'.trans (add_le_add_left (mul_le_mul_of_nonneg_right ha (hw' 2)) _),
    h2'.trans (mul_le_mul_of_nonneg_right ha (hw' 1)), hm, ?_⟩
  intro m h
  rw [prefix_columns hz]
  exact hn m h

end
end Bellman.RightPilot.Continue25
