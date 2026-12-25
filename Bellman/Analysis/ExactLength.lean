import Bellman.Analysis.Polygon
import Bellman.SO2.Polygonal

open Set Bellman.SO2
noncomputable section
namespace Bellman.Analysis

/-- The length is exactly the chord sum, even for zero steps. -/
theorem polygon_length (p : ℕ → ℂ) (N : ℕ) :
    length ⟨polygon p N, continuous_polygon p N⟩ =
      ENNReal.ofReal (∑ j ∈ Finset.range N, ‖p (j+1) - p j‖) := by
  apply (polygon_length_le p N).antisymm
  by_cases hn : N = 0
  · simp [hn]
  have hN : 0 < N := Nat.pos_of_ne_zero hn
  have mono : Monotone (gridNode N) := by
    intro i j hij
    change min ((i : ℝ) / N) 1 ≤ min ((j : ℝ) / N) 1
    exact min_le_min_right _ (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity))
  have node (k : ℕ) (hk : k ≤ N) : polygon p N (gridNode N k) = p k := by
    apply polygon_node _ hN hk
    have hp : (0 : ℝ) < N := by exact_mod_cast hN
    change (N : ℝ) * min ((k : ℝ) / N) 1 = k
    rw [min_eq_left ((div_le_one hp).mpr (by exact_mod_cast hk))]
    field_simp
  apply le_trans _ (partition_le_length _ N mono)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  change _ ≤ edist (polygon p N (gridNode N (i+1))) (polygon p N (gridNode N i))
  rw [node _ h,node _ h.le,edist_dist,dist_eq_norm]

end Bellman.Analysis

namespace Bellman.Calibration

/-- A bound is only needed when the actual position changes. -/
def RealSteps : ℂ → ℝ → List (ℂ × ℂ) → Prop
  | _, _, [] => True
  | _, _, [_] => True
  | r, ρ, x :: y :: l => (x.1 ≠ y.1 → ‖r + x.2‖ ≤ ρ) ∧ RealSteps (r+x.2) ρ (y::l)

theorem virtual_edge (xs : List (ℂ × ℂ)) (r : ℂ) (ρ : ℝ) (h : RealSteps r ρ xs) :
    edgeWork r xs ≤ ρ * chainLength (xs.map Prod.fst) := by
  induction xs generalizing r with
  | nil => simp [edgeWork,chainLength]
  | cons x xs ih =>
    cases xs with
    | nil => simp [edgeWork,chainLength]
    | cons y l =>
      rw [RealSteps] at h
      have e : dot (r+x.2) (x.1-y.1) ≤ ρ * ‖y.1-x.1‖ := by
        by_cases z : x.1 = y.1
        · simp [z]
        apply (dot_le _ _).trans
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_right (h.1 z) (norm_nonneg _)
      simp only [edgeWork,List.map_cons,chainLength,mul_add]
      exact add_le_add e (ih _ h.2)

theorem true_step_work (xs : List (ℂ × ℂ)) (ρ : ℝ) (bal : totalForce xs = 0)
    (h : RealSteps 0 ρ xs) : totalWork xs ≤ ρ * chainLength (xs.map Prod.fst) := by
  have w := virtual_edge xs 0 ρ h
  rw [edgeWork_eq,bal] at w
  simpa [dot] using w

end Bellman.Calibration
