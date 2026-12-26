import Bellman.RightPilot.Arc25.BoundaryVisits
import Bellman.RightPilot.Arc25.ChainPoints
import Bellman.RightPilot.Arc25.PhysicalDirections
import Bellman.RightPilot.Arc25.TurnSet

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap
noncomputable section

/-- Only the 22 marks of the original finite problem need to be supplied.
In particular the extremal direction for each moving point is not prescribed
by a choice of vertex in advance. -/
structure MarkSupport (z cut : ℝ) (xs : List ℂ) (v : Fin 22 → ℂ) : Prop where
  point : ∀ a, v a ∈ xs ∧ SupportsOn {p | p ∈ xs} (cis (cut+markAngle z a)) (v a)
  edge : dot (Complex.I*cis cut) (v 21) < dot (Complex.I*cis cut) (v 0)

theorem extend_marks {z cut : ℝ} {xs : List ℂ} {v : Fin 22 → ℂ}
    (h : MarkSupport z cut xs v) (k : ℕ) :
    ∃ p : Whole k → ℂ, (∀ a, p (.inl a) = v a) ∧
      ∀ i, p i ∈ xs ∧ SupportsOn {y | y ∈ xs} (cis (cut+angleAt z k i)) (p i) := by
  have hne := List.ne_nil_of_mem (h.point 0).1
  choose w hw using fun i => max_point hne (cis (cut+angleAt z k i))
  refine ⟨Sum.elim v (fun t => w (.inr t)),fun _ => rfl,?_⟩
  rintro (a|t)
  · exact h.point a
  · exact hw (.inr t)

def reframe (z cut : ℝ) (xs : List ℂ) (j : ℕ) :=
  coordinates z (unturn (cut-frameAngle z) (xs.getD j 0))

theorem reframe_value {z cut : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) {xs : List ℂ} {y : ℂ}
    (hy : y ∈ xs) :
    physical z (reframe z cut xs (xs.idxOf y)) = unturn (cut-frameAngle z) y := by
  rw [reframe,restore hz,at_index hy]

theorem reframe_length {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (cut : ℝ)
    {xs : List ℂ} (hne : xs ≠ []) :
    (∑ j ∈ Finset.range (xs.length-1), ‖physical z (reframe z cut xs (j+1)) -
      physical z (reframe z cut xs j)‖) = chainLength xs := by
  rw [chain_sum hne]
  simp only [reframe,restore hz,unturn_dist]

theorem reframe_max {z cut : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) {xs : List ℂ} {y : ℂ}
    {α : ℝ} (hy : y ∈ xs ∧ SupportsOn {p | p ∈ xs} (cis (cut+α)) y) :
    let K := unturn (cut-frameAngle z) '' {p | p ∈ xs}
    let w := physical z (reframe z cut xs (xs.idxOf y))
    w ∈ K ∧ ∀ u ∈ K, dot (cis (frameAngle z+α)) u ≤ dot (cis (frameAngle z+α)) w := by
  dsimp only
  rw [reframe_value hz hy.1]
  apply unturn_support hy.1
  rw [show cut-frameAngle z+(frameAngle z+α) = cut+α by ring]
  exact hy.2

/-- All visits, cuts and moving support choices are obtained for each
mesh from the same finite marked chain. -/
theorem geometric_visits {z cut : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500)
    {xs : List ℂ} (hn : xs.Nodup)
    (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    {v : Fin 22 → ℂ} (h : MarkSupport z cut xs v) (k : ℕ) :
    ∃ τ : Visit k, (∀ t, τ t ≤ xs.length-1) ∧
      SupportsVisits z (unturn (cut-frameAngle z) '' {y | y ∈ xs}) (reframe z cut xs) k τ ∧
      Chronology (fun a => xs.idxOf (v a)) τ := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [lo],by linarith only [hi]⟩
  obtain ⟨p,hm,hp⟩ := extend_marks h k
  have hedge : dot (Complex.I*cis cut) (p (lastMark k)) <
      dot (Complex.I*cis cut) (p (firstMark k)) := by
    rw [lastMark,firstMark,hm,hm]
    exact h.edge
  have hc := boundary_chronology lo hi hn he hmin p hp hedge
  have hσ : markTimes xs p = fun a => xs.idxOf (v a) := by
    funext a
    rw [markTimes,hm]
  rw [hσ] at hc
  refine ⟨sourceTimes xs p,?_,?_,hc⟩
  · intro t
    exact Nat.le_sub_one_of_lt (List.idxOf_lt_length (hp (includeSource t)).1)
  · apply supportsVisits_of_marked_max hz (σ := fun i => xs.idxOf (v i)) hc.atomic
    · intro i
      exact reframe_max hz (h.point i)
    · intro d i j
      exact reframe_max hz (hp (.inr (d,i,j)))

end
end Bellman.RightPilot.Arc25.Gap
