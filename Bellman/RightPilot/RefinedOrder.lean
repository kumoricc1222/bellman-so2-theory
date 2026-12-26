import Bellman.RightPilot.RefinedData

open Bellman.SO2 Bellman.SO2.S27 Bellman.SO2.S27.OrderCover
namespace Bellman.RightPilot.Refined

def atPos (i : Fin 25) : Fin 25 := label i.val

theorem bijection : Function.Bijective atPos := by
  have inj : ∀ i j, atPos i = atPos j → i = j := by decide +kernel
  exact (Finite.injective_iff_bijective).mp (fun {i j} => inj i j)

private def anchor (label : Fin 25) : Option ℕ :=
  if label = 24 then some 0 else if label = 12 then some 1 else
    if label = 0 then some 2 else none

private def advance (phase : ℕ) : List ℕ → Option ℕ
  | [] => some phase
  | a::as => if phase = a then advance (phase+1) as else none

set_option maxRecDepth 40000 in
private theorem anchor_boundary : (List.finRange 25).filterMap anchor = [2,1,0] := by
  decide +kernel

private theorem anchor_value {a : Fin 25} {x : ℕ} (h : anchor a = some x) :
    (a = 24 ∧ x = 0) ∨ (a = 12 ∧ x = 1) ∨ (a = 0 ∧ x = 2) := by
  by_cases h24 : a = 24
  · simp [anchor,h24] at h
    exact Or.inl ⟨h24,h.symm⟩
  by_cases h12 : a = 12
  · simp [anchor,h24,h12] at h
    exact Or.inr (Or.inl ⟨h12,h.symm⟩)
  by_cases h0 : a = 0
  · simp [anchor,h24,h12,h0] at h
    exact Or.inr (Or.inr ⟨h0,h.symm⟩)
  · simp [anchor,h24,h12,h0] at h

private theorem anchor_ordered {order : List (Fin 25)}
    (h : CyclicEndRemoval (List.finRange 25) order)
    (h₁ : order.idxOf 24 < order.idxOf 12) (h₂ : order.idxOf 12 < order.idxOf 0) :
    order.filterMap anchor = [0,1,2] := by
  have hn := h.perm.nodup_iff.mpr (List.nodup_finRange _)
  have hp : List.Pairwise (fun i j => order.idxOf i < order.idxOf j) order := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa only [List.idxOf_getElem hn] using hij
  have hmono {a b : Fin 25} {x y : ℕ}
      (ha : anchor a = some x) (hb : anchor b = some y)
      (hab : order.idxOf a < order.idxOf b) : x ≤ y := by
    rcases anchor_value ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases anchor_value hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  have hs : (order.filterMap anchor).Pairwise (· ≤ ·) := by
    rw [List.pairwise_filterMap]
    exact hp.imp (fun hab _ ha _ hb => hmono (by simpa using ha) (by simpa using hb) hab)
  have hh := h.perm.filterMap anchor
  rw [anchor_boundary] at hh
  exact List.eq_of_perm_of_sorted (hh.trans (by decide)) hs (by decide)

private theorem follow (l : List (Fin 25)) (k : ℕ) :
    consume config k (l.map Fin.val) = advance k (l.filterMap anchor) := by
  induction l generalizing k with
  | nil => rfl
  | cons i l ih =>
    have same (i j : Fin 25) : i.val = j.val ↔ i = j := Fin.ext_iff.symm
    have h₂ : i.val = 24 ↔ i = 24 := same i 24
    have h₁ : i.val = 12 ↔ i = 12 := same i 12
    have h₀ : i.val = 0 ↔ i = 0 := same i 0
    simp only [List.map_cons,consume,config,List.filterMap_cons,anchor,next,h₂,h₁,h₀]
    split_ifs <;> simp only [advance,config] <;> (try split_ifs) <;>
      first | rfl | exact ih _ | (subst k; exact ih _) | contradiction

private theorem good_sound {g first len : ℕ} {late : List (Fin 25)}
    (hh : goodCut first len g = true)
    (hp : (strip 25 first len).Perm (late.map Fin.val)) :
    ∃ mask, (mask ∈ masks g ∨ mask = 0) ∧ ∃ flip : Bool,
      ∀ i ∈ alphabet g, ((mask.testBit (i : Fin 25).val = true) ↔
        if flip then i ∈ late.map atPos else i ∉ late.map atPos) := by
  let a := orderMask (alphabet g)
  let b := orderMask ((strip 25 first len).map label) &&& a
  let c := a ^^^ b
  have hcase : b = 0 ∨ c = 0 ∨ c ∈ masks g ∨ b ∈ masks g := of_decide_eq_true hh
  have ht {i : Fin 25} (hi : i ∈ alphabet g) : b.testBit i.val = true ↔ i ∈ late.map atPos := by
    have ha := (orderMask_testBit _ i).mpr hi
    change (orderMask ((strip 25 first len).map label) &&& a).testBit i.val = true ↔ _
    rw [Nat.testBit_land,show a.testBit i.val = true from ha,Bool.and_true,orderMask_testBit]
    have perm : ((strip 25 first len).map label).Perm (late.map atPos) := by
      simpa only [List.map_map,Function.comp_def,atPos] using hp.map label
    exact perm.mem_iff
  have hf {i : Fin 25} (hi : i ∈ alphabet g) : c.testBit i.val = true ↔ i ∉ late.map atPos := by
    change (a ^^^ b).testBit i.val = true ↔ _
    rw [Nat.testBit_xor,show a.testBit i.val = true from (orderMask_testBit _ i).mpr hi]
    cases h : b.testBit i.val
    · have hnot : i ∉ late.map atPos := fun hlate => Bool.noConfusion (h.symm.trans ((ht hi).mpr hlate))
      simp [hnot]
    · have hyes : i ∈ late.map atPos := (ht hi).mp h
      simp [hyes]
  rcases hcase with h0 | h0 | hm | hm
  · exact ⟨b,Or.inr h0,true,fun i hi => by simpa using ht hi⟩
  · exact ⟨c,Or.inr h0,false,fun i hi => by simpa using hf hi⟩
  · exact ⟨c,Or.inl hm,false,fun i hi => by simpa using hf hi⟩
  · exact ⟨b,Or.inl hm,true,fun i hi => by simpa using ht hi⟩

/-- The same group covers every physical cut, with all ties assigned together.
Positions are in angular order and bits refer to the original forest labels. -/
theorem covered {order : List (Fin 25)} (h : CyclicEndRemoval (List.finRange 25) order)
    (h₁ : order.idxOf 24 < order.idxOf 12) (h₂ : order.idxOf 12 < order.idxOf 0)
    (visit : Fin 25 → ℕ) (ht : order.Pairwise (fun a b => visit (atPos a) ≤ visit (atPos b))) :
    ∃ g < 13, ∀ j : ℕ, ∃ mask, (mask ∈ masks g ∨ mask = 0) ∧ ∃ flip : Bool,
      ∀ i ∈ alphabet g, ((mask.testBit (i : Fin 25).val = true) ↔
        if flip then j < visit i else visit i ≤ j) := by
  have cons : consume config 0 (order.map Fin.val) = some 3 := by
    rw [follow,anchor_ordered h h₁ h₂]; rfl
  have cy : CyclicEndRemoval (List.range 25) (order.map Fin.val) := by
    rw [← show (List.finRange 25).map Fin.val = List.range 25 by decide]
    exact h.map Fin.val
  obtain ⟨s,hs,cuts,v,hv,hzero,hn,hcuts⟩ := run_of_cyclic25 rfl 0 groups cy cons
  have ha : config.accepts v.node = true := by simp [config,hn]
  obtain ⟨g,hg,hgc⟩ := checkFast_sound checked hs hv hzero ha
  refine ⟨g,List.mem_range.mp hg,?_⟩
  intro j
  obtain ⟨early,late,he,hE,hL⟩ := chronological_cut (fun i => visit (atPos i)) j ht
  have all (i : Fin 25) : i ∈ order.map atPos := by
    obtain ⟨l,hl⟩ := bijection.2 i
    exact List.mem_map.mpr ⟨l,h.perm.mem_iff.mpr (List.mem_finRange _),hl⟩
  have hlate (i : Fin 25) : i ∈ late.map atPos ↔ j < visit i := by
    constructor
    · intro hi
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hi
      exact hL l hl
    · intro hi
      have hi' := all i
      rw [he,List.map_append,List.mem_append] at hi'
      apply hi'.resolve_left
      intro hi''
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hi''
      exact (not_le.mpr hi) (hE l hl)
  by_cases hk : early.length = 0
  · refine ⟨0,Or.inr rfl,false,?_⟩
    intro i _
    have hmem := all i
    rw [he,List.length_eq_zero_iff.mp hk,List.nil_append] at hmem
    simp [Nat.zero_testBit,not_le.mpr ((hlate i).mp hmem), (hlate i).mp hmem]
  have hlen : early.length ≤ (order.map Fin.val).length := by simp [he]
  obtain ⟨t,ht',htail⟩ := hcuts early.length (Nat.pos_of_ne_zero hk) hlen
  have hp : (strip 25 t.first t.remaining).Perm (late.map Fin.val) := by
    simpa [he,config] using htail
  obtain ⟨mask,hmask,flip,hcut⟩ := good_sound (hgc t ht') hp
  exact ⟨mask,hmask,flip,fun i hi => by simpa only [hlate,not_lt] using hcut i hi⟩

end Bellman.RightPilot.Refined
