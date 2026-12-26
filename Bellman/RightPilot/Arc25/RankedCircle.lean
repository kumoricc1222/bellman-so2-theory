import Bellman.RightPilot.Arc25.Chronology
import Mathlib.Data.Finset.Sort

open Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap

def cell {k : ℕ} : Whole k → ℕ
  | .inl a => a.val+1
  | .inr (d,_,j) => gapPos d j

def offset {k : ℕ} : Whole k → ℕ
  | .inl _ => 0
  | .inr (_,i,_) => i.val+1

theorem merged_eq {k : ℕ} (x : Whole k) :
    mergedRank k x = cell x * (k+2) + offset x := by
  rcases x with a|⟨d,i,j⟩
  · rfl
  · exact Nat.add_assoc _ _ _

theorem offset_lt {k : ℕ} (x : Whole k) : offset x < k+2 := by
  rcases x with a|⟨d,i,j⟩
  · exact Nat.succ_pos _
  · exact Nat.succ_lt_succ i.isLt

theorem cell_le {k : ℕ} {x y : Whole k} (h : mergedRank k x ≤ mergedRank k y) :
    cell x ≤ cell y := by
  rw [merged_eq,merged_eq] at h
  by_contra! hb
  have hm := Nat.mul_le_mul_right (k+2) (show cell y+1 ≤ cell x from hb)
  rw [Nat.add_mul,one_mul] at hm
  have := offset_lt y
  omega

theorem slots_unique (d e : Fin 2) (j l : Fin 3) (h : gapPos d j = gapPos e l) :
    d = e ∧ j = l := by
  have hu : ∀ a b : Fin 2, ∀ c f : Fin 3, gapPos a c = gapPos b f → a = b ∧ c = f := by
    decide +kernel
  exact hu d e j l h

theorem merged_injective (k : ℕ) : Function.Injective (mergedRank k) := by
  intro x y h
  have hc := le_antisymm (cell_le h.le) (cell_le h.ge)
  rw [merged_eq,merged_eq,hc] at h
  have h' := Nat.add_left_cancel h
  rcases x with a|⟨d,i,j⟩ <;> rcases y with b|⟨e,u,v⟩
  · exact congrArg Sum.inl (Fin.ext (Nat.succ.inj hc))
  · exact False.elim (Nat.zero_ne_add_one _ h')
  · exact False.elim (Nat.zero_ne_add_one _ h'.symm)
  · obtain ⟨rfl,rfl⟩ := slots_unique d e j v hc
    have hi : i = u := Fin.ext (Nat.succ.inj h')
    rw [hi]

def firstMark (k : ℕ) : Whole k := .inl 0
def lastMark (k : ℕ) : Whole k := .inl 21

theorem merged_ends {k : ℕ} (x : Whole k) :
    mergedRank k (firstMark k) ≤ mergedRank k x ∧
    mergedRank k x ≤ mergedRank k (lastMark k) := by
  refine ⟨?_,(merged_bounds k x).2⟩
  have hg : 1 ≤ cell x := by
    rcases x with a|⟨d,i,j⟩
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · change 1 ≤ gapPos d j
      fin_cases d <;> fin_cases j <;> decide
  rw [merged_eq x]
  exact (Nat.mul_le_mul_right (k+2) hg).trans (Nat.le_add_right _ _)

private theorem sort_by_rank {α : Type*} (rank : α → ℕ)
    (hinj : Function.Injective rank) (pool : Finset α) :
    ∃ inner : List α, (∀ x, x ∈ inner ↔ x ∈ pool) ∧
      inner.Pairwise (fun i j => rank i < rank j) := by
  letI : LinearOrder α := LinearOrder.lift' rank hinj
  exact ⟨pool.sort (· ≤ ·),fun _ => Finset.mem_sort _,pool.sort_sorted_lt⟩

/-- A single strictly ranked lift contains every source and mark once. -/
theorem ranked_circle (k : ℕ) :
    ∃ inner : List (Whole k),
      let circle := firstMark k :: (inner ++ [lastMark k])
      (∀ x, x ∈ circle) ∧ circle.Pairwise (fun i j => mergedRank k i < mergedRank k j) := by
  classical
  let pool := (Finset.univ.erase (firstMark k)).erase (lastMark k)
  obtain ⟨inner,hmem,hord⟩ := sort_by_rank _ (merged_injective k) pool
  have mem (x : Whole k) : x ∈ inner ↔ x ≠ lastMark k ∧ x ≠ firstMark k := by
    simp [hmem,pool]
  refine ⟨inner,?_⟩
  dsimp only
  constructor
  · intro x
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,mem]
    tauto
  · rw [List.pairwise_cons,List.pairwise_append]
    refine ⟨?_,hord,by simp,?_⟩
    · intro x hx
      have hx' : firstMark k ≠ x := by
        rcases List.mem_append.mp hx with h|h
        · exact (mem _ |>.mp h).2.symm
        · rw [List.mem_singleton.mp h]
          intro e
          have := congrArg (mergedRank k) e
          change 1*(k+2) = 22*(k+2) at this
          omega
      exact lt_of_le_of_ne (merged_ends x).1 ((merged_injective k).ne hx')
    · intro x hx y hy
      rw [List.mem_singleton.mp hy]
      exact lt_of_le_of_ne (merged_ends x).2 ((merged_injective k).ne ((mem _).mp hx).1)

end Bellman.RightPilot.Arc25.Gap
