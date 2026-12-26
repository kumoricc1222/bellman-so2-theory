import Bellman.SO2.S27.ProjectedCuts
import Mathlib.Data.Nat.Bitwise

/-! Lift a gate on a projected list of labels to every chronological cut
of a traversal. Tied visit times are allowed. -/
namespace Bellman.SO2.S27
open Set

def orderMask : List (Fin 25) → ℕ
  | [] => 0
  | i::is => (2^i.val) ||| orderMask is

theorem orderMask_testBit (xs : List (Fin 25)) (i : Fin 25) :
    (orderMask xs).testBit i.val = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [orderMask,Nat.zero_testBit]
  | cons j js ih =>
    rw [orderMask,Nat.testBit_lor,Nat.testBit_two_pow,Bool.or_eq_true_iff,ih]
    rw [decide_eq_true_eq,Fin.val_inj,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def Gate.alphabetCheck (g : Gate) (alphabet : List (Fin 25)) : Bool :=
  (List.finRange 10).all (fun f => decide (g.weight f = 0) ||
    (List.finRange 3).all (fun i => decide (labelOf f i ∈ alphabet))) &&
    (decide (g.split = 0) || decide ((24 : Fin 25) ∈ alphabet ∧ (0 : Fin 25) ∈ alphabet))

theorem Gate.alphabetCheck_sound {g : Gate} {alphabet : List (Fin 25)}
    (hc : g.alphabetCheck alphabet = true) {z l q : ℝ} {n : ℂ} (i : AtomicSource)
    (hi : sourceForce z l q n (fun f => g.weight f) g.split i ≠ 0) :
    sourceLabel i ∈ alphabet := by
  obtain ⟨hf,hs⟩ := Bool.and_eq_true_iff.mp hc
  cases i with
  | inl fi =>
    rcases fi with ⟨f,i⟩
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hf f (List.mem_finRange f)) with hw | hslots
    · have h : g.weight f = 0 := of_decide_eq_true hw
      exact (hi (by simp [sourceForce,h])).elim
    · exact of_decide_eq_true (List.all_eq_true.mp hslots i (List.mem_finRange i))
  | inr i =>
    rcases Bool.or_eq_true_iff.mp hs with hw | hends
    · have h : g.split = 0 := of_decide_eq_true hw
      fin_cases i <;> exact (hi (by simp [sourceForce,h])).elim
    · have h : (24 : Fin 25) ∈ alphabet ∧ (0 : Fin 25) ∈ alphabet := of_decide_eq_true hends
      fin_cases i
      · exact h.1
      · exact h.2

def Gate.allowsMask (g : Gate) (m : ℕ) : Bool := decide (m ∈ g.masks ∨ m = 0)

def Gate.coversOrder (g : Gate) (alphabet order : List (Fin 25)) : Bool :=
  let projected := order.filter (fun i => decide (i ∈ alphabet))
  (List.range (projected.length+1)).all fun k =>
    g.allowsMask (orderMask (projected.take k)) || g.allowsMask (orderMask (projected.drop k))

theorem chronological_cut (visit : Fin 25 → ℕ) (j : ℕ)
    {xs : List (Fin 25)} (hs : xs.Pairwise (fun a b => visit a ≤ visit b)) :
    ∃ early late : List (Fin 25), xs = early++late ∧
      (∀ i ∈ early, visit i ≤ j) ∧ (∀ i ∈ late, j < visit i) := by
  induction hs with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | @cons a xs hhead _ ih =>
    by_cases h : visit a ≤ j
    · obtain ⟨p,s,he,hp,hs⟩ := ih
      refine ⟨a::p,s,by rw [he]; rfl,?_,hs⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h
      · exact hp i hi
    · refine ⟨[],a::xs,rfl,by simp,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact lt_of_not_ge h
      · exact (lt_of_not_ge h).trans_le (hhead i hi)

theorem Gate.coversOrder_sound {g : Gate} {alphabet order : List (Fin 25)}
    (ha : g.alphabetCheck alphabet = true) (hc : g.coversOrder alphabet order = true)
    (horder : ∀ i, i ∈ order) (visit : Fin 25 → ℕ)
    (hchron : order.Pairwise (fun a b => visit a ≤ visit b))
    (z l q : ℝ) (n : ℂ) (j : ℕ) :
    ∃ mask, (mask ∈ g.masks ∨ mask = 0) ∧ ∃ flip : Bool,
      ∀ i : AtomicSource, sourceForce z l q n (fun f => g.weight f) g.split i ≠ 0 →
      (mask.testBit (sourceLabel i).val = true ↔
        if flip then j < visit (sourceLabel i) else visit (sourceLabel i) ≤ j) := by
  let projected := order.filter (fun i => decide (i ∈ alphabet))
  have hchron' : projected.Pairwise (fun a b => visit a ≤ visit b) := hchron.sublist List.filter_sublist
  obtain ⟨early,late,he,hE,hL⟩ := chronological_cut visit j hchron'
  have hk : early.length ∈ List.range (projected.length+1) := by
    rw [List.mem_range,he,List.length_append]
    omega
  have ht : projected.take early.length = early := by simp [he]
  have hd : projected.drop early.length = late := by simp [he]
  have hstep := List.all_eq_true.mp hc early.length hk
  rw [ht,hd] at hstep
  have hmem (i : AtomicSource) (hi : sourceForce z l q n (fun f => g.weight f) g.split i ≠ 0) :
      sourceLabel i ∈ early ∨ sourceLabel i ∈ late := by
    have h : sourceLabel i ∈ projected := List.mem_filter.mpr
      ⟨horder _,decide_eq_true (g.alphabetCheck_sound ha i hi)⟩
    rwa [he,List.mem_append] at h
  rcases Bool.or_eq_true_iff.mp hstep with hE' | hL'
  · refine ⟨orderMask early, of_decide_eq_true hE',false,?_⟩
    intro i hi
    rw [orderMask_testBit]
    refine ⟨hE _,?_⟩
    intro hh
    exact (hmem i hi).resolve_right fun hl => (not_le.mpr (hL _ hl)) hh
  · refine ⟨orderMask late, of_decide_eq_true hL',true,?_⟩
    intro i hi
    rw [orderMask_testBit]
    refine ⟨hL _,?_⟩
    intro hh
    exact (hmem i hi).resolve_left fun he => (not_le.mpr hh) (hE _ he)

theorem GateRow.mass_le_chain_of_order (z : Icc (1/4 : ℝ) S28.e27)
    {r : GateRow} {gates : List Gate}
    (hz : r.Z.Contains (z:ℝ)) (hc : r.check gates = true) {g : Gate} (hg : g ∈ gates)
    {alphabet order : List (Fin 25)} (ha : g.alphabetCheck alphabet = true)
    (ho : g.coversOrder alphabet order = true) (hp : ∀ i, i ∈ order)
    {n : ℂ} (hn : ‖n‖ = 1) {K : Set ℂ} (x : ℕ → ℂ) (visit : Fin 25 → ℕ) (k : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (hv : ∀ i, visit i ≤ k)
    (ht : order.Pairwise (fun a b => visit a ≤ visit b))
    (hs : AtomicContacts z (branchAngles z).1 (branchAngles z).2 n K (fun i => x (visit i)))
    (hforest : ∀ f, m ≤ supportCost (legA z) (legB z) K
      (forestNormal z (branchAngles z).1 (branchAngles z).2 n f)) :
    candidateMass z*m ≤ ∑ j ∈ Finset.range k, ‖x (j+1)-x j‖ :=
  r.mass_le_chain_of_projected_cuts z hz hc hg hn x visit k hm hv hs hforest
    (fun j _ => g.coversOrder_sound ha ho hp visit ht z (branchAngles z).1 (branchAngles z).2 n j)

end Bellman.SO2.S27
