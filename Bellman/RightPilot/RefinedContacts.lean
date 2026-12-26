import Bellman.RightPilot.RefinedOrder
import Bellman.RightPilot.RefinedAngles
import Bellman.RightPilot.Tied
import Bellman.SO2.S28.Anchors

open Set Bellman.SO2 Bellman.SO2.S26
open scoped Bellman.SO2.S28
namespace Bellman.RightPilot.Refined

/-- Fixed-angle forest for the refinement below 6/25. The entire order
chooses one of twelve gate lists or the common eleven-label template. -/
theorem contacts {xs : List ℂ} (A : S28.Anchors xs) {z : ℝ}
    (lo : 1/5 ≤ z) (hi : z ≤ 1/4)
    (hn : xs.Nodup) (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) :
    ∃ pt : Fin 25 → ℂ,
      S27.AtomicContacts z (parameter z) q0 (cis A.angle) {x | x ∈ xs} pt ∧
      (∀ i, pt i ∈ xs) ∧ pt 24 = xs.get A.first ∧ pt 12 = xs.get A.middle ∧
      pt 0 = xs.get A.last ∧
      ∃ g < 13, ∀ j : ℕ, ∃ mask, (mask ∈ masks g ∨ mask = 0) ∧ ∃ flip : Bool,
        ∀ i ∈ alphabet g, (mask.testBit (i : Fin 25).val = true ↔
          if flip then j < xs.idxOf (pt i) else xs.idxOf (pt i) ≤ j) := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  let ang (i : Fin 25) := A.angle + turn (S28.theta z) i
  haveI : Nonempty (Fin xs.length) := ⟨A.first⟩
  have hex (i : Fin 25) := exists_maxAt (m := xs.length) xs.get (cis (ang i))
  choose other hOther using hex
  let idx (i : Fin 25) := if i = 24 then A.first else if i = 12 then A.middle else
    if i = 0 then A.last else other i
  have a0 : ang 0 = A.angle := by change A.angle + 0 = _; rw [add_zero]
  have a12 : ang 12 = A.angle + Real.pi := rfl
  have a24 : ang 24 = A.angle + 2 * Real.pi := rfl
  have i0 : idx 0 = A.last := by simp [idx]
  have i12 : idx 12 = A.middle := by simp [idx]
  have i24 : idx 24 = A.first := by simp [idx]
  have hidx (i : Fin 25) : MaxAt xs.get (cis (ang i)) (idx i) := by
    by_cases h : i = 24
    · rw [h, i24, a24, cis_periodic]; exact A.first_max
    by_cases g : i = 12
    · rw [g, i12, a12, cis_add_pi]; exact A.middle_max
    by_cases k : i = 0
    · rw [k, i0, a0]; exact A.last_max
    simpa only [idx,h,g,k,if_false] using hOther i
  let v (i : Fin 25) := xs.get (idx i)
  let pt (i : Fin 25) := v (rank i)
  have mv (i) : v i ∈ xs := List.get_mem _ _
  have sup (i) : SupportsOn {x | x ∈ xs} (cis (ang i)) (v i) := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.get_of_mem hx
    exact hidx i j
  have val (i) : dot (cis (ang i)) (v i) = support {x | x ∈ xs} (cis (ang i)) :=
    (dot_le_support (List.finite_toSet xs).isCompact (mv i) _).antisymm
      (support_le ⟨v i,mv i⟩ (sup i))
  have hf : v 24 = xs.get A.first := congrArg xs.get i24
  have hm : v 12 = xs.get A.middle := congrArg xs.get i12
  have ht : v 0 = xs.get A.last := congrArg xs.get i0
  refine ⟨pt,⟨?_,?_⟩,fun i => mv _,hf,hm,ht,?_⟩
  · intro f i
    rw [S27.direction_agrees_with_label hz, parameter_eq, ← turn_label, mul_comm, ← cis_add]
    exact val (rank (S27.labelOf f i))
  · have x := val 24
    have y := val 0
    rw [a24,cis_periodic] at x
    rw [a0] at y
    exact x.trans y.symm
  have mono : StrictMono ang := fun _ _ h => add_lt_add_left (turn_sorted lo hi h) _
  have ran (i : Fin 25) : ang i ∈ Icc A.angle (A.angle+2*Real.pi) := by
    rw [← a24, ← a0]
    exact ⟨mono.monotone (by omega),mono.monotone (by omega)⟩
  obtain ⟨order,hcy,time⟩ := tied_traversal hn he hmin v ang A.angle mv sup ran 0 24 a0 a24
    (fun _ h => congrArg v (mono.injective (h.trans a0.symm)))
    (fun _ h => congrArg v (mono.injective (h.trans a24.symm)))
    (by rw [hf,ht]; exact A.tangential_lt) (fun _ _ h _ => Or.inl (mono h))
  have mem (i : Fin 25) : i ∈ order := hcy.perm.mem_iff.mpr (List.mem_finRange _)
  have fm : xs.idxOf (v 24) < xs.idxOf (v 12) := by
    rw [hf,hm,List.get_eq_getElem,List.get_eq_getElem,List.idxOf_getElem hn,List.idxOf_getElem hn]
    exact A.first_lt_middle
  have mt : xs.idxOf (v 12) < xs.idxOf (v 0) := by
    rw [hm,ht,List.get_eq_getElem,List.get_eq_getElem,List.idxOf_getElem hn,List.idxOf_getElem hn]
    exact A.middle_lt_last
  have inv : ∀ i, rank (atPos i) = i := by decide +kernel
  apply covered hcy (idxOf_lt_of_mark_time_lt time (mem _) (mem _) fm)
    (idxOf_lt_of_mark_time_lt time (mem _) (mem _) mt) (fun i => xs.idxOf (pt i))
  simpa only [pt,inv] using time

end Bellman.RightPilot.Refined
