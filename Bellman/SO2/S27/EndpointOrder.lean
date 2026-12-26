import Bellman.SO2.S27.EndpointOrderData
import Bellman.SO2.S27.LowOrderTrace

namespace Bellman.SO2.S27.EndpointOrder
open OrderCover FiniteGateFirstCell

private theorem next_comm (node mark : ℕ) :
    (LowOrderCover.next node mark).map (· / 4) = next (node/4) mark := by
  by_cases hF : LowOrderCover.mark19 mark = 24
  · by_cases hp : node/4 = 0 <;> simp [LowOrderCover.next,next,hF,hp,Option.map] <;>
      split <;> split <;> omega
  by_cases hM : LowOrderCover.mark19 mark = 12
  · by_cases hp : node/4 = 1 <;> simp [LowOrderCover.next,next,hF,hM,hp,Option.map] <;>
      split <;> split <;> omega
  by_cases hT : LowOrderCover.mark19 mark = 0
  · by_cases hp : node/4 = 2 <;> simp [LowOrderCover.next,next,hF,hM,hT,hp,Option.map] <;>
      split <;> split <;> omega
  simp [LowOrderCover.next,next,hF,hM,hT,Option.map]
  split <;> split <;> omega

private theorem consume_comm (x : ℕ) (xs : List ℕ) :
    (consume LowOrderCover.config x xs).map (· / 4) = consume config (x/4) xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [consume,config,LowOrderCover.config,← next_comm]
    cases h : LowOrderCover.next x a with
    | none => rfl
    | some n => exact ih n

private theorem decode (xs : List (Fin 25)) :
    (LowOrderCover.project xs).map LowOrderCover.mark19 = xs.filter (fun i => decide (i ∈ alphabet19)) := by
  rw [LowOrderCover.project,List.map_map]
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases hi : i ∈ alphabet19 <;> simp [hi,LowOrderCover.mark19_encode,ih]

private theorem alphabet_sub (g : ℕ) : alphabet g ⊆ alphabet19 := by
  by_cases h10 : g = 10
  · simpa only [alphabet,h10,if_true] using (by decide : alphabet11 ⊆ alphabet19)
  by_cases h9 : g = 9
  · simp only [alphabet,h10,if_false,FiniteGateFirstCell.alphabet,h9,if_true]
    exact List.Subset.refl _
  · simp only [alphabet,h10,if_false,FiniteGateFirstCell.alphabet,h9]
    decide

private theorem goodCut_sound {g first len : ℕ} {late : List (Fin 25)}
    (hh : goodCut first len g = true)
    (hp : (strip 19 first len).Perm (LowOrderCover.project late)) :
    ∃ mask, (mask ∈ masks g ∨ mask = 0) ∧ ∃ flip : Bool,
      ∀ i ∈ alphabet g, ((mask.testBit (i : Fin 25).val = true) ↔
        if flip then i ∈ late else i ∉ late) := by
  let a := orderMask (alphabet g)
  let b := orderMask (LowOrderCover.remaining first len) &&& a
  let c := a ^^^ b
  have hcase : b = 0 ∨ c = 0 ∨ c ∈ masks g ∨ b ∈ masks g := of_decide_eq_true hh
  have ht {i : Fin 25} (hi : i ∈ alphabet g) : b.testBit i.val = true ↔ i ∈ late := by
    have ha := (orderMask_testBit _ i).mpr hi
    change (orderMask (LowOrderCover.remaining first len) &&& a).testBit i.val = true ↔ _
    rw [Nat.testBit_land,show a.testBit i.val = true from ha,Bool.and_true,orderMask_testBit]
    have hper : (LowOrderCover.remaining first len).Perm ((LowOrderCover.project late).map LowOrderCover.mark19) := by
      simpa only [LowOrderCover.remaining,strip,List.map_map,Function.comp_def] using hp.map LowOrderCover.mark19
    rw [hper.mem_iff,decode,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.left,fun h => ⟨h,alphabet_sub g hi⟩⟩
  have hf {i : Fin 25} (hi : i ∈ alphabet g) : c.testBit i.val = true ↔ i ∉ late := by
    change (a ^^^ b).testBit i.val = true ↔ _
    rw [Nat.testBit_xor,show a.testBit i.val = true from (orderMask_testBit _ i).mpr hi]
    cases h : b.testBit i.val
    · have hnot : i ∉ late := fun hlate => Bool.noConfusion (h.symm.trans ((ht hi).mpr hlate))
      simp [hnot]
    · have hyes : i ∈ late := (ht hi).mp h
      simp [hyes]
  rcases hcase with h0 | h0 | hm | hm
  · exact ⟨b,Or.inr h0,true,fun i hi => by simpa using ht hi⟩
  · exact ⟨c,Or.inr h0,false,fun i hi => by simpa using hf hi⟩
  · exact ⟨c,Or.inl hm,false,fun i hi => by simpa using hf hi⟩
  · exact ⟨b,Or.inl hm,true,fun i hi => by simpa using ht hi⟩

/-- At the 30-degree endpoint all geometric cuts are covered by a fixed
certified forest for the complete order. Equal visit times remain permitted. -/
theorem endpoint_order_covered {order : List (Fin 25)} (h : CyclicEndRemoval (List.finRange 25) order)
    (h₁ : order.idxOf 24 < order.idxOf 12) (h₂ : order.idxOf 12 < order.idxOf 0)
    (visit : Fin 25 → ℕ) (ht : order.Pairwise (fun a b => visit a ≤ visit b)) :
    ∃ g < 11, ∀ j : ℕ, ∃ mask, (mask ∈ masks g ∨ mask = 0) ∧ ∃ flip : Bool,
      ∀ i ∈ alphabet g, ((mask.testBit (i : Fin 25).val = true) ↔ if flip then j < visit i else visit i ≤ j) := by
  obtain ⟨_,_,_,u,_,_,hphase,hcons,_⟩ := LowOrderCover.run_of_chronology h h₁ h₂
  have hcons' : consume config 0 (LowOrderCover.project order) = some 3 := by
    rw [← show LowOrderCover.start/4 = 0 from rfl,← consume_comm,hcons]
    exact congrArg some hphase
  obtain ⟨s,hs,cuts,v,hv,hzero,hn,hcuts⟩ := run_of_cyclic19 rfl 0 groups
    (LowOrderCover.project_cyclic h) hcons'
  have ha : config.accepts v.node = true := by simp [config,hn]
  obtain ⟨g,hg,hgc⟩ := checkFast_sound checked hs hv hzero ha
  refine ⟨g,List.mem_range.mp hg,?_⟩
  intro j
  obtain ⟨early,late,he,hE,hL⟩ := chronological_cut visit j ht
  have hp : LowOrderCover.project order = LowOrderCover.project early ++ LowOrderCover.project late := by
    rw [he,LowOrderCover.project,List.filter_append,List.map_append]
    rfl
  have hVisit (i : Fin 25) : i ∈ order := h.perm.mem_iff.mpr (List.mem_finRange i)
  have hlate (i : Fin 25) : i ∈ late ↔ j < visit i := by
    refine ⟨hL i,?_⟩
    intro hv
    have hm := hVisit i
    rw [he,List.mem_append] at hm
    exact hm.resolve_left (fun he => (not_le.mpr hv) (hE i he))
  by_cases hk : (LowOrderCover.project early).length = 0
  · refine ⟨0,Or.inr rfl,false,?_⟩
    intro i hi
    have hnot : i ∉ early := by
      intro hm
      have ha := alphabet_sub g hi
      have hz : (early.filter (fun i => decide (i ∈ alphabet19))).length = 0 := by
        simpa only [LowOrderCover.project,List.length_map] using hk
      have hh : i ∈ early.filter (fun i => decide (i ∈ alphabet19)) :=
        List.mem_filter.mpr ⟨hm,decide_eq_true ha⟩
      simp [List.length_eq_zero_iff.mp hz] at hh
    have hh := hVisit i
    rw [he,List.mem_append] at hh
    have hlt := hL _ (hh.resolve_left hnot)
    simp [Nat.zero_testBit,not_le.mpr hlt]
  have hklen : (LowOrderCover.project early).length ≤ (LowOrderCover.project order).length := by simp [hp]
  obtain ⟨t,ht',htail⟩ := hcuts (LowOrderCover.project early).length (Nat.pos_of_ne_zero hk) hklen
  have htail' : (strip 19 t.first t.remaining).Perm (LowOrderCover.project late) := by simpa [hp] using htail
  obtain ⟨mask,hmask,flip,hcut⟩ := goodCut_sound (hgc t ht') htail'
  exact ⟨mask,hmask,flip,fun i hi => by simpa only [hlate,not_lt] using hcut i hi⟩

end Bellman.SO2.S27.EndpointOrder
