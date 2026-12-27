import Bellman.RightPilot.Arc24.Tail.Cuts
import Bellman.RightPilot.Arc24.Tail.Physical
import Bellman.RightPilot.Arc24.Tail.Geometry.Complete
import Bellman.RightPilot.Arc25.RefinedSupport
import Bellman.RightPilot.RefinedSolution

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Tail
open Arc25 Arc25.Gap

/-- On a shortest ordering of extreme points, all four groups are handled
by the same six atoms and the same two mesh windows. -/
theorem direct_from_event {z : ℝ} (ep : Prefix.event ≤ z) (hi : z ≤ Continue25.Contact.threshold)
    (g : ℕ) (hg : g ∈ [8,9,10,11]) :
    Refined.DirectAt z (Joined.mass z) g := by
  have lo := Prefix.event_mem.1.trans ep
  have hb := hi.trans_lt Continue25.Contact.threshold_spec.1.2
  have hj : z ∈ Joined.interval := ⟨by linarith only [lo],hb.le⟩
  have hu : z ≤ 119/500 := by linarith only [hb]
  intro xs A hn he hmin m _ hl pt hc hmem hF _ hT hcuts
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [lo],by linarith only [hu]⟩
  have h := refined_mark_support_of_mem hz A hc hmem hF hT
  have hf : Set.Finite {y | y ∈ xs} := List.finite_toSet xs
  have hne : Set.Nonempty {y | y ∈ xs} := ⟨pt (original 0),(h.point 0).1⟩
  let φ := A.angle-frameAngle z
  choose τ hτ using Tail.geometric_visits lo hi hn he hmin h
  rw [← reframe_length hz A.angle (List.ne_nil_of_mem (h.point 0).1)]
  refine Tail.physical_of_cuts hj (hf.image (unturn φ)).isBounded
    (unturn_cost hf.isBounded hne hl φ) τ (fun k => (hτ k).1)
    (fun k => (hτ k).2.1) ?_
  intro k n _
  obtain ⟨a,b,hab,hb,rev,hm,ht⟩ := chronology_cut (hτ k).2.2 n
  obtain ⟨mask,hmask,flip,hf⟩ := hcuts n
  refine Tail.cut_of_rank hj ep hab hb rev ?_ ht
  refine wide_of_refined hg (Nat.div_le_div_right hab)
    (show mask ∈ 0 :: Refined.masks g from List.mem_cons.mpr hmask.symm)
    (flip ^^ rev) ?_
  intro l hl
  rw [hf _ hl]
  have h' := hm l
  change xs.idxOf (pt (original l)) ≤ n ↔ _ at h'
  cases flip <;> cases rev <;> simp [oriented] at h' ⊢ <;> omega

theorem direct {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ Continue25.Contact.threshold)
    (g : ℕ) (hg : g ∈ [8,9,10,11]) :
    Refined.DirectAt z (Joined.mass z) g :=
  direct_from_event (by linarith only [lo,Prefix.event_spec.1.2]) hi g hg

end Bellman.RightPilot.Arc24.Tail
