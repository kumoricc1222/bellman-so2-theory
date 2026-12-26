import Bellman.RightPilot.Arc25.WideProjection
import Bellman.RightPilot.Arc25.GeometryVisits
import Bellman.RightPilot.Arc25.RefinedSupport
import Bellman.RightPilot.RefinedSolution

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25
open Arc25 Arc25.Gap

/-- The shared 17-label test never forces a tie between the two
independent angular parameters used at the ends of a block. -/
theorem cut_of_rank {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500)
    (pos : AtomSigns z) (disk : Bounds z)
    {k n a b : ℕ} {τ : Visit k} (hab : a ≤ b) (hb : b ≤ 22*(k+2))
    (rev : Bool) (hp : WidePair (rankGap k a (hab.trans hb)) (rankGap k b hb))
    (ht : ∀ t, τ t ≤ n ↔ oriented rev (a < sourceRank k t ∧ sourceRank k t ≤ b)) :
    ‖cutPrefix (loads z k) τ n‖ ≤ 1 := by
  classical
  let i := rankGap k a (hab.trans hb)
  let j := rankGap k b hb
  have hij : i ≤ j := Nat.div_le_div_right hab
  have hu : a%(k+2) ≤ k+1 := by have := Nat.mod_lt a (by omega : 0 < k+2); omega
  have hv : b%(k+2) ≤ k+1 := by have := Nat.mod_lt b (by omega : 0 < k+2); omega
  have he : i = j → a%(k+2) ≤ b%(k+2) := by
    intro h
    have hh : a/(k+2) = b/(k+2) := congrArg Fin.val h
    have h₁ := Nat.mod_add_div a (k+2)
    have h₂ := Nat.mod_add_div b (k+2)
    rw [hh] at h₁
    omega
  have hmem (t : MeshSource 6 2 k) :
      (t ∈ before k j (b%(k+2)) ∧ t ∉ before k i (a%(k+2))) ↔
        (a < sourceRank k t ∧ sourceRank k t ≤ b) := by
    dsimp only [i,j]
    rw [rank_before_iff,rank_before_iff]
    omega
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [lo],by linarith only [hi]⟩
  have hnorm := wide_chord hz (by linarith only [hi]) (window21 lo hi).1
    ((radius21 lo hi).2.trans (by norm_num)) pos.post disk hij hp
    (before_enclosed lo hi k i _ hu) (before_enclosed lo hi k j _ hv)
  have sub := before_mono hij hu (q := b%(k+2)) he
  cases rev
  · rw [cutPrefix_nested _ _ _ _ _ sub]
    · exact hnorm
    · intro t
      simpa only [oriented,Bool.false_eq_true,if_false,hmem] using ht t
  · have bal : ∑ t, loads z k t = 0 :=
      windowLoad_balance (atoms z) (starts z) (ends z) (fun _ => windowForce z) k
        (atoms_balance ⟨hz.1.le,hz.2.le⟩) (fun _ => windowForce_balance z)
    rw [cutPrefix_nested_compl _ _ _ _ _ sub bal]
    · rw [norm_sub_rev]
      exact hnorm
    · intro t
      simpa only [oriented,if_true,hmem] using ht t

/-- All four non-template groups use precisely the same calibration.
The template with a moving edge is treated separately. -/
theorem direct {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 119/500)
    (pos : AtomSigns z) (disk : Bounds z)
    (g : ℕ) (hg : g ∈ [8,9,10,11]) :
    Refined.DirectAt z (mass z (P z) (r z) (s z)) g := by
  intro xs A hn he hmin m _ hl pt hc hmem hF _ hT hcuts
  have h := refined_mark_support lo hi A hc hmem hF hT
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [lo],by linarith only [hi]⟩
  have hf : Set.Finite {y | y ∈ xs} := List.finite_toSet xs
  have hne : Set.Nonempty {y | y ∈ xs} := ⟨pt (original 0),(h.point 0).1⟩
  let φ := A.angle-frameAngle z
  choose τ hτ using geometric_visits lo hi hn he hmin h
  rw [← reframe_length hz A.angle (List.ne_nil_of_mem (h.point 0).1)]
  refine physical_of_cuts lo hi pos (hf.image (unturn φ)).isBounded
    (unturn_cost hf.isBounded hne hl φ) τ (fun k => (hτ k).1)
    (fun k => (hτ k).2.1) ?_
  intro k n _
  obtain ⟨a,b,hab,hb,rev,hm,ht⟩ := chronology_cut (hτ k).2.2 n
  obtain ⟨mask,hmask,flip,hf⟩ := hcuts n
  refine cut_of_rank lo hi pos disk hab hb rev ?_ ht
  refine wide_of_refined hg (Nat.div_le_div_right hab)
    (show mask ∈ 0 :: Refined.masks g from List.mem_cons.mpr hmask.symm)
    (flip ^^ rev) ?_
  intro l hl
  rw [hf _ hl]
  have h' := hm l
  change xs.idxOf (pt (original l)) ≤ n ↔ _ at h'
  cases flip <;> cases rev <;> simp [oriented] at h' ⊢ <;> omega

end Bellman.RightPilot.Continue25
