import Bellman.RightPilot.Arc25.Regroup
import Bellman.RightPilot.Arc25.GeometryVisits

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap

/-- The direct route from the existing group-11 mask test uses no
hypothesis on the order of tied marks beyond the geometric chronology. -/
theorem block_of_refined {visit : Fin 25 → ℕ} (hc : RefinedCuts visit)
    {k : ℕ} {τ : Visit k} (ht : Chronology (fun a => visit (original a)) τ)
    (n : ℕ) : BlockAt τ n := by
  obtain ⟨a,b,hab,hb,rev,hm,hs⟩ := chronology_cut ht n
  have ha := allowed_of_refined hc (n := n)
    (i := rankGap k a (hab.trans hb)) (j := rankGap k b hb)
    (Nat.div_le_div_right hab) rev hm
  exact blockAt_of_rank hab hb rev (certified_of_allowed ha) hs

/-- S25 calibration for the entire fixed group with index 11 of
the pre-existing 25-label partition. This theorem includes all mesh
choices, the limiting argument and the rotation back to physical units. -/
theorem refined_arc_lower {z m cut : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500)
    {xs : List ℂ} (hn : xs.Nodup)
    (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    (hl : ∀ w : ℂ, ‖w‖ = 1 → m ≤ supportCost (legA z) (legB z) {y | y ∈ xs} w)
    {pt : Fin 25 → ℂ} (h : MarkSupport z cut xs (fun a => pt (original a)))
    (hc : RefinedCuts (fun i => xs.idxOf (pt i))) :
    mass z (P z) (r z) (s z) * m ≤ chainLength xs := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [lo],by linarith only [hi]⟩
  have hf : Set.Finite {y | y ∈ xs} := List.finite_toSet xs
  have hne : Set.Nonempty {y | y ∈ xs} := ⟨pt (original 0),(h.point 0).1⟩
  let φ := cut-frameAngle z
  choose τ hτ using geometric_visits (by linarith only [lo]) hi hn he hmin h
  rw [← reframe_length hz cut (List.ne_nil_of_mem (h.point 0).1)]
  exact physical_block_lower lo hi (hf.image (unturn φ)).isBounded
    (unturn_cost hf.isBounded hne hl φ) τ (fun k => (hτ k).1)
    (fun k => (hτ k).2.1) (fun k n _ => block_of_refined hc (hτ k).2.2 n)

end Bellman.RightPilot.Arc25.Gap
