import Bellman.SO2.FiniteBoundary
import Bellman.SO2.Crossing
import Bellman.SO2.MarkedChronology

/-! Finite convex traversal and ordered support markers. -/
namespace Bellman.Geometry

open Bellman.SO2

theorem shortest_boundary_route (xs : List ℂ) (hne : xs ≠ []) :
    ∃ (visit boundary : List ℂ),
      visit.Nodup ∧
      {y | y ∈ visit} = (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ ∧
      convexHull ℝ {y | y ∈ visit} = convexHull ℝ {x | x ∈ xs} ∧
      chainLength visit ≤ chainLength xs ∧
      OrientedBoundary boundary ∧ CyclicEndRemoval boundary visit :=
  exists_cyclic_shortest_extreme_traversal xs hne

theorem interleaved_support {m : ℕ} [Nonempty (Fin m)] (pts : Fin m → ℂ)
    (hw : ∀ n : ℂ, ‖n‖ = 1 → ∀ i j, MaxAt pts n i → MaxAt pts (-n) j → i ≠ j) :
    ∃ (n : ℂ) (i j k : Fin m), ‖n‖ = 1 ∧ i < j ∧ j < k ∧
      MaxAt pts n i ∧ MaxAt pts (-n) j ∧ MaxAt pts n k :=
  exists_interleaved_supports pts hw


/-- Strict projection width rules out a common extremizer of opposite directions. -/
theorem interleaved_of_width {m : ℕ} [Nonempty (Fin m)] (pts : Fin m → ℂ)
    (hw : ∀ n : ℂ, ‖n‖ = 1 → ∃ j k, dot n (pts j) < dot n (pts k)) :
    ∃ (n : ℂ) (i j k : Fin m), ‖n‖ = 1 ∧ i < j ∧ j < k ∧
      MaxAt pts n i ∧ MaxAt pts (-n) j ∧ MaxAt pts n k := by
  apply exists_interleaved_supports pts
  intro n hn i j hi hj hij
  subst j
  obtain ⟨u, v, huv⟩ := hw n hn
  have h₁ := hi v
  have h₂ := hj u
  rw [neg_dot, neg_dot] at h₂
  linarith

/-- A noncollinear triple forces positive projection width in every unit direction. -/
theorem width_of_det {m : ℕ} (pts : Fin m → ℂ) (i j k : Fin m)
    (hdet : (pts j - pts i).re * (pts k - pts i).im -
            (pts j - pts i).im * (pts k - pts i).re ≠ 0)
    (n : ℂ) (hn : ‖n‖ = 1) :
    ∃ u v, dot n (pts u) < dot n (pts v) := by
  classical
  by_contra! h
  have hj : dot n (pts j) = dot n (pts i) := le_antisymm (h i j) (h j i)
  have hk : dot n (pts k) = dot n (pts i) := le_antisymm (h i k) (h k i)
  have hn' : n.re*n.re + n.im*n.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hn]
    norm_num
  unfold dot at hj hk
  simp only [Complex.sub_re, Complex.sub_im] at hdet
  apply hdet
  have h₁ : n.re * ((pts j).re - (pts i).re) + n.im * ((pts j).im - (pts i).im) = 0 := by
    linarith only [hj]
  have h₂ : n.re * ((pts k).re - (pts i).re) + n.im * ((pts k).im - (pts i).im) = 0 := by
    linarith only [hk]
  calc
    _ = (n.re*n.re + n.im*n.im) *
        (((pts j).re - (pts i).re) * ((pts k).im - (pts i).im) -
         ((pts j).im - (pts i).im) * ((pts k).re - (pts i).re)) := by rw [hn', one_mul]
    _ = 0 := by
      linear_combination
        (n.re * ((pts k).im - (pts i).im) - n.im * ((pts k).re - (pts i).re)) * h₁ -
        (n.re * ((pts j).im - (pts i).im) - n.im * ((pts j).re - (pts i).re)) * h₂
end Bellman.Geometry
