import Bellman.RightPilot.Arc24.Tail.Sum
import Bellman.RightPilot.Arc25.WideProjection
import Bellman.RightPilot.Arc25.GeometryVisits

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Tail
open Arc25 Arc25.Gap

/-- The shared 17-label test never forces a tie between the two
independent angular parameters used at the ends of a block. -/
theorem cut_of_rank {z : ℝ} (hj : z ∈ Joined.interval) (lo : Prefix.event ≤ z)
    {k n a b : ℕ} {τ : Visit k} (hab : a ≤ b) (hb : b ≤ 22*(k+2))
    (rev : Bool) (hp : WidePair (rankGap k a (hab.trans hb)) (rankGap k b hb))
    (ht : ∀ t, τ t ≤ n ↔ oriented rev (a < sourceRank k t ∧ sourceRank k t ≤ b)) :
    ‖cutPrefix (Tail.loads z k) τ n‖ ≤ 1 := by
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
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨(Joined.ranges hj).1.1,
    (Joined.ranges hj).1.2.trans (by norm_num)⟩
  have hnorm := chord hj lo hij hp
    (Tail.before_enclosed hj k i _ hu) (Tail.before_enclosed hj k j _ hv)
  have sub := before_mono hij hu (q := b%(k+2)) he
  cases rev
  · rw [cutPrefix_nested _ _ _ _ _ sub]
    · exact hnorm
    · intro t
      simpa only [oriented,Bool.false_eq_true,if_false,hmem] using ht t
  · have bal : ∑ t, Tail.loads z k t = 0 :=
      windowLoad_balance (Tail.atoms z) (Tail.starts z) (Tail.ends z) (fun _ => windowForce z) k
        (Tail.atoms_balance ⟨hz.1.le,hz.2.le⟩) (fun _ => windowForce_balance z)
    rw [cutPrefix_nested_compl _ _ _ _ _ sub bal]
    · rw [norm_sub_rev]
      exact hnorm
    · intro t
      simpa only [oriented,if_true,hmem] using ht t

end Bellman.RightPilot.Arc24.Tail
