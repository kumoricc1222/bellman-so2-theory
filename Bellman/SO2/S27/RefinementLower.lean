import Bellman.SO2.S27.RefinementAutomaton
import Bellman.SO2.S27.OrderTrace
import Bellman.SO2.S27.OrderMasks
import Bellman.SO2.S28.ArcVisitBarriers
import Mathlib.Data.List.Enum

namespace Bellman.SO2.S27
open OrderCover Set

def finStrip (first len : ℕ) : List (Fin 25) :=
  (List.range len).map fun i => ⟨(first+i)%25,Nat.mod_lt _ (by decide)⟩

private theorem maskOf_eq (first len : ℕ) (hlen : len ≤ 25) :
    let tail := orderMask (finStrip first len)
    let front :=  33554431 ^^^ tail
    maskOf first len = tail ∨ maskOf first len = front := by
  have normalized (f : Fin 25) (n : Fin 26) :
      let tail := orderMask (finStrip f.val n.val)
      let front :=  33554431 ^^^ tail
      maskOf f.val n.val = tail ∨ maskOf f.val n.val = front := by
    have check : (List.finRange 25).all (fun f => (List.finRange 26).all (fun n =>
      let tail := orderMask (finStrip f.val n.val)
      decide (maskOf f.val n.val = tail ∨ maskOf f.val n.val = 33554431 ^^^ tail))) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check f
      (List.mem_finRange f)) n (List.mem_finRange n))
  have hmask : maskOf first len = maskOf (first%25) len := by
    unfold maskOf
    simp only [Nat.mod_add_mod]
  have hstrip : finStrip first len = finStrip (first%25) len := by
    unfold finStrip
    simp only [Nat.mod_add_mod]
  rw [hmask,hstrip]
  exact normalized ⟨first%25,Nat.mod_lt _ (by decide)⟩ ⟨len,by omega⟩

theorem finStrip_perm {first len : ℕ} {xs : List (Fin 25)}
    (h : (strip 25 first len).Perm (xs.map Fin.val)) : (finStrip first len).Perm xs := by
  have hh := h.map (fun i : ℕ => (⟨i%25,Nat.mod_lt _ (by decide)⟩ : Fin 25))
  simp only [strip,finStrip,List.map_map,Function.comp_def,Nat.mod_mod] at hh ⊢
  have he : (xs.map fun i => (⟨i.val%25,Nat.mod_lt _ (by decide)⟩ : Fin 25)) = xs :=
    List.map_id'' (fun i => Fin.ext (Nat.mod_eq_of_lt i.isLt)) xs
  rwa [he] at hh

private theorem canonical_cut {first len : ℕ} {xs : List (Fin 25)}
    (hlen : len ≤ 25) (h : (strip 25 first len).Perm (xs.map Fin.val)) :
    ∃ flip : Bool, ∀ i : Fin 25, (maskOf first len).testBit i.val = true ↔
      if flip then i ∈ xs else i ∉ xs := by
  have hperm := finStrip_perm h
  have hbit (i : Fin 25) : (orderMask (finStrip first len)).testBit i.val = true ↔ i ∈ xs :=
    (orderMask_testBit _ i).trans hperm.mem_iff
  rcases maskOf_eq first len hlen with hm | hm
  · exact ⟨true,fun i => hm ▸ hbit i⟩
  · refine ⟨false,fun i => ?_⟩
    have hfull : (33554431:ℕ).testBit i.val = true := by
      have he : ∀ j : Fin 25, (33554431:ℕ).testBit j.val = true := by decide +kernel
      exact he i
    rw [hm,Nat.testBit_xor,hfull]
    change (true ^^ (orderMask (finStrip first len)).testBit i.val) = true ↔ i ∉ xs
    cases h : (orderMask (finStrip first len)).testBit i.val
    · simp [← hbit i,h]
    · simp [← hbit i,h]

/-- Connect a checked refinement table to the real chronological cuts
of the same force vector. The table accepts precisely its chosen
refinement language through the execution hypothesis. -/
theorem refinement_lower_of_checked (z : Icc (1/4 : ℝ) S28.e27) {r : GateRow} {gs : List Gate}
    (hz : r.Z.Contains (z:ℝ)) (hgate : r.check gs = true)
    (late : Bool) (masks : Array (List ℕ)) {states : Array State} {s : ℕ}
    (hnum : gs.length = masks.size)
    (hmasks : gs.zipIdx.all (fun (g,i) => decide (g.masks = masks[i]?.getD [])) = true)
    (hcover : checkFast (refinementConfig late masks)
      (initial (refinementConfig late masks) refinementStart (List.range masks.size)) states = true)
    {order : List (Fin 25)} (hcy : CyclicEndRemoval (List.finRange 25) order)
    (hrun : consume (refinementConfig late masks) refinementStart (order.map Fin.val) = some s)
    (haccept : (refinementConfig late masks).accepts s = true)
    {n : ℂ} (hn : ‖n‖ = 1) {K : Set ℂ} (x : ℕ → ℂ) (visit : Fin 25 → ℕ) (N : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (hv : ∀ i, visit i ≤ N) (ht : order.Pairwise (fun a b => visit a ≤ visit b))
    (hs : AtomicContacts z (branchAngles z).1 (branchAngles z).2 n K (fun i => x (visit i)))
    (hforest : ∀ f, m ≤ supportCost (legA z) (legB z) K
      (forestNormal z (branchAngles z).1 (branchAngles z).2 n f)) :
    candidateMass z*m ≤ ∑ j ∈ Finset.range N, ‖x (j+1)-x j‖ := by
  have hcy' : CyclicEndRemoval (List.range 25) (order.map Fin.val) := by
    have hh := hcy.map Fin.val
    have he : (List.finRange 25).map Fin.val = List.range 25 := by decide +kernel
    exact he ▸ hh
  obtain ⟨u,hu,cuts,w,hw,hzero,hnode,hcuts⟩ :=
    run_of_cyclic25 rfl refinementStart (List.range masks.size) hcy' hrun
  rw [← hnode] at haccept
  obtain ⟨g,hg,hgood⟩ := checkFast_sound hcover hu hw hzero haccept
  have hG : g < gs.length := by rw [hnum]; exact List.mem_range.mp hg
  let G := gs[g]
  have hgm : G.masks = masks[g]?.getD [] := by
    have h := List.all_eq_true.mp hmasks
    rw [List.forall_mem_zipIdx'] at h
    exact of_decide_eq_true (h g hG)
  apply r.mass_le_chain_of_projected_cuts z hz hgate (List.getElem_mem hG) hn x visit N hm hv hs hforest
  intro j _
  obtain ⟨early,tail,he,hE,hL⟩ := chronological_cut visit j ht
  have hVisit (i : Fin 25) : i ∈ order := hcy.perm.mem_iff.mpr (List.mem_finRange i)
  have hlate (i : Fin 25) : i ∈ tail ↔ j < visit i := by
    refine ⟨hL i,?_⟩
    intro hv
    have h := hVisit i
    rw [he,List.mem_append] at h
    exact h.resolve_left (fun ha => (not_le.mpr hv) (hE i ha))
  by_cases hnil : early = []
  · refine ⟨0,Or.inr rfl,false,?_⟩
    intro i _
    have h := hVisit (sourceLabel i)
    rw [he,hnil,List.nil_append] at h
    simp [not_le.mpr (hL _ h)]
  have hl : early.length ≤ (order.map Fin.val).length := by rw [he]; simp
  obtain ⟨t,ht',hperm⟩ := hcuts early.length (List.length_pos_iff.mpr hnil) hl
  have hPerm : (strip 25 t.first t.remaining).Perm (tail.map Fin.val) := by
    have lenMap : (early.map Fin.val).length = early.length := by simp
    rw [he,List.map_append,← lenMap,List.drop_left] at hperm
    exact hperm
  have hlen : t.remaining ≤ 25 := by
    have h' := hPerm.length_eq
    simp only [strip_length,List.length_map] at h'
    have ho := hcy.perm.length_eq
    rw [he,List.length_append,List.length_finRange] at ho
    omega
  by_cases hEmpty : t.remaining = 0
  · have ht0 : tail = [] := by
      apply List.length_eq_zero_iff.mp
      have hi := hPerm.length_eq
      simpa [hEmpty] using hi.symm
    refine ⟨0,Or.inr rfl,true,?_⟩
    intro i _
    simp [← hlate,ht0]
  have hb := hgood t ht'
  have hbit : maskOf t.first t.remaining ∈ G.masks := by
    rw [hgm]
    simpa [refinementConfig,hEmpty] using hb
  obtain ⟨flip,hm⟩ := canonical_cut hlen hPerm
  refine ⟨maskOf t.first t.remaining,Or.inl hbit,flip,?_⟩
  intro i _
  cases flip <;> simpa only [Bool.false_eq_true,if_true,if_false,hlate,not_lt] using hm (sourceLabel i)

end Bellman.SO2.S27
