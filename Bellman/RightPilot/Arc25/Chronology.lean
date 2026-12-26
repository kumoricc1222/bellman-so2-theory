import Bellman.RightPilot.Arc25.CyclicTime
import Bellman.RightPilot.Arc25.MarkedBlocks

open Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap

/-- Use a single circular list. The six fixed sources already occur
among the 22 marks, so inserting them twice is unnecessary. -/
abbrev Whole (k : ℕ) := MeshSource 22 2 k

def mergedRank (k : ℕ) : Whole k → ℕ
  | .inl a => markRank k a
  | .inr u => sourceRank k (.inr u)

def mergedTime {k : ℕ} (σ : Fin 22 → ℕ) (τ : Visit k) : Whole k → ℕ
  | .inl a => σ a
  | .inr u => τ (.inr u)

def includeSource {k : ℕ} : MeshSource 6 2 k → Whole k
  | .inl a => .inl (atomMark a)
  | .inr u => .inr u

theorem merged_bounds (k : ℕ) (x : Whole k) :
    0 < mergedRank k x ∧ mergedRank k x ≤ 22*(k+2) := by
  rcases x with a|⟨d,b,j⟩
  · exact ⟨Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), Nat.mul_le_mul_right _ a.isLt⟩
  · have hg : gapPos d j ≤ 16 := by fin_cases d <;> fin_cases j <;> decide
    have h := Nat.mul_le_mul_right (k+2) hg
    change 0 < gapPos d j*(k+2)+b.val+1 ∧ gapPos d j*(k+2)+b.val+1 ≤ 22*(k+2)
    omega

theorem merged_source_rank {k : ℕ} (x : MeshSource 6 2 k) :
    mergedRank k (includeSource x) = sourceRank k x := by
  rcases x with a|u
  · fin_cases a <;> rfl
  · rfl

/-- Geometric ordering hypotheses for a mesh. Mark and source times
refer to the same vertices even when several supports occur together. -/
structure Chronology {k : ℕ} (σ : Fin 22 → ℕ) (τ : Visit k) : Prop where
  atomic : ∀ a, τ (.inl a) = σ (atomMark a)
  visits : ∃ circle order : List (Whole k),
    CyclicEndRemoval circle order ∧
    order.Pairwise (fun x y => mergedTime σ τ x ≤ mergedTime σ τ y) ∧
    (∀ x, x ∈ circle) ∧ circle.Pairwise (fun x y => mergedRank k x < mergedRank k y)

theorem chronology_cut {k : ℕ} {σ : Fin 22 → ℕ} {τ : Visit k}
    (h : Chronology σ τ) (n : ℕ) :
    ∃ a b : ℕ, ∃ hab : a ≤ b, ∃ hb : b ≤ 22*(k+2), ∃ rev : Bool,
      (∀ t, σ t ≤ n ↔ oriented rev ((rankGap k a (hab.trans hb)).val ≤ t.val ∧
        t.val < (rankGap k b hb).val)) ∧
      (∀ t, τ t ≤ n ↔ oriented rev (a < sourceRank k t ∧ sourceRank k t ≤ b)) := by
  obtain ⟨ha,circle,order,hc,ht,hm,hr⟩ := h
  obtain ⟨a,b,hab,hb,he⟩ := cyclic_rank_cut hc ht (merged_bounds k) hm hr n
  obtain ⟨rev,hblock⟩ : ∃ rev : Bool, ∀ x,
      mergedTime σ τ x ≤ n ↔ oriented rev (a < mergedRank k x ∧ mergedRank k x ≤ b) := by
    rcases he with he|he
    · exact ⟨false,he⟩
    · exact ⟨true,he⟩
  refine ⟨a,b,hab,hb,rev,?_,?_⟩
  · intro t
    have eq := markRank_between (hab.trans hb) hb t
    exact (hblock (.inl t)).trans (iff_of_eq (congrArg (oriented rev) (propext eq)))
  · intro t
    have heq : mergedTime σ τ (includeSource t) = τ t := by
      rcases t with i|i
      · exact (ha i).symm
      · rfl
    simpa only [heq,merged_source_rank] using hblock (includeSource t)

end Bellman.RightPilot.Arc25.Gap
