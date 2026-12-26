import Bellman.SO2.WeakMarkedBoundary
import Bellman.SO2.SupportOrder

/-! Choose the direction and traversal orientation for the S28 anchor
contact list. The lower endpoint of the common support line is visited
first. -/

open Set

namespace Bellman.SO2.S28

structure Anchors (xs : List ℂ) where
  angle : ℝ
  first : Fin xs.length
  middle : Fin xs.length
  last : Fin xs.length
  first_lt_middle : first < middle
  middle_lt_last : middle < last
  first_max : MaxAt xs.get (cis angle) first
  middle_max : MaxAt xs.get (-cis angle) middle
  last_max : MaxAt xs.get (cis angle) last
  tangential_lt : dot (Complex.I*cis angle) (xs.get first) <
    dot (Complex.I*cis angle) (xs.get last)

private def reverseIndex (xs : List ℂ) (i : Fin xs.length) : Fin xs.reverse.length :=
  ⟨xs.length-1-i.val,by simpa using Nat.sub_one_sub_lt_of_lt i.isLt⟩

private theorem get_reverseIndex (xs : List ℂ) (i : Fin xs.length) :
    xs.reverse.get (reverseIndex xs i) = xs.get i := by
  simp only [List.get_eq_getElem, List.getElem_reverse, reverseIndex]
  congr 1
  omega

private theorem reverseIndex_lt {xs : List ℂ} {i j : Fin xs.length} (h : i < j) :
    reverseIndex xs j < reverseIndex xs i := by
  change xs.length-1-j.val < xs.length-1-i.val
  have hi := i.isLt
  have hj := j.isLt
  have h' : i.val < j.val := h
  omega

private theorem maxAt_reverse {xs : List ℂ} {n : ℂ} {i : Fin xs.length}
    (h : MaxAt xs.get n i) : MaxAt xs.reverse.get n (reverseIndex xs i) := by
  intro j
  rw [get_reverseIndex]
  have hj : j.val < xs.length := by simpa only [List.length_reverse] using j.isLt
  let k : Fin xs.length := ⟨xs.length-1-j.val,Nat.sub_one_sub_lt_of_lt hj⟩
  have hk : reverseIndex xs k = j := by
    apply Fin.ext
    dsimp [reverseIndex,k]
    omega
  rw [← hk, get_reverseIndex]
  exact h k

/-- Either the chain is flat in some unit direction or it has the three
S28 anchor visits after a possible reversal. -/
theorem flat_or_oriented_anchors (xs : List ℂ) (hne : xs ≠ []) (hn : xs.Nodup) :
    (∃ p₀ ∈ xs, ∃ n : ℂ, ‖n‖ = 1 ∧ ∀ p ∈ xs, dot n p = dot n p₀) ∨
    ∃ ys : List ℂ, (ys = xs ∨ ys = xs.reverse) ∧ Nonempty (Anchors ys) := by
  haveI : Nonempty (Fin xs.length) := ⟨⟨0,List.length_pos_iff.mpr hne⟩⟩
  by_cases hw : ∀ n : ℂ, ‖n‖ = 1 → ∀ i j : Fin xs.length,
      MaxAt xs.get n i → MaxAt xs.get (-n) j → i ≠ j
  · right
    obtain ⟨n,i,j,k,hu,hij,hjk,hi,hj,hk⟩ := exists_interleaved_supports xs.get hw
    let t := n.arg
    have ht : cis t = n := by
      have he := Complex.norm_mul_exp_arg_mul_I n
      rw [hu] at he
      simpa [cis,t] using he
    rw [← ht] at hi hj hk hu
    have hik : xs.get i ≠ xs.get k := fun h =>
      (hij.trans hjk).ne ((List.nodup_iff_injective_get.mp hn) h)
    have heq : dot (cis t) (xs.get i) = dot (cis t) (xs.get k) :=
      (hk i).antisymm (hi k)
    have hU : cis t ≠ 0 := fun he => by simp [he] at hu
    rcases lt_or_gt_of_ne (tangential_projection_ne hU hik heq) with htik | htki
    · exact ⟨xs,Or.inl rfl,⟨⟨t,i,j,k,hij,hjk,hi,hj,hk,htik⟩⟩⟩
    · refine ⟨xs.reverse,Or.inr rfl,⟨⟨t,reverseIndex xs k,reverseIndex xs j,reverseIndex xs i,
        reverseIndex_lt hjk,reverseIndex_lt hij,maxAt_reverse hk,maxAt_reverse hj,
        maxAt_reverse hi,?_⟩⟩⟩
      simpa only [get_reverseIndex] using htki
  · left
    push_neg at hw
    obtain ⟨n,hu,i,j,hi,hj,rfl⟩ := hw
    refine ⟨xs.get i,List.get_mem _ _,n,hu,fun p hp => ?_⟩
    obtain ⟨j,rfl⟩ := List.get_of_mem hp
    have h := hj j
    rw [neg_dot,neg_dot] at h
    exact (hi j).antisymm (le_of_neg_le_neg h)

end Bellman.SO2.S28
