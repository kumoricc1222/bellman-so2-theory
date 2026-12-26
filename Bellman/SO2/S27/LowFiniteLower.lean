import Bellman.SO2.S27.LowOrderTrace
import Bellman.SO2.S27.LowGateRows
import Bellman.SO2.S27.AtomicChronology
import Bellman.SO2.Approximation
import Mathlib.Data.List.Enum

namespace Bellman.SO2.S27.LowOrderCover
open OrderCover FiniteGateFirstCell Set

private theorem alphabet_sub (g : ℕ) : alphabet g ⊆ alphabet19 := by
  by_cases hg : g = 9
  · simpa only [alphabet,if_pos hg] using (List.Subset.refl alphabet19)
  · simpa only [alphabet,if_neg hg] using (by decide : alphabet17 ⊆ alphabet19)

private theorem decode (xs : List (Fin 25)) :
    (project xs).map mark19 = xs.filter (fun i => decide (i ∈ alphabet19)) := by
  rw [project,List.map_map]
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases hi : i ∈ alphabet19
    · simp [hi,mark19_encode hi,ih]
    · simp [hi,ih]

private theorem goodCut_sound {g first len : ℕ} {gate : Gate} {late : List (Fin 25)}
    (hm : gate.masks = groupMasks g) (hh : goodCut first len g = true)
    (hp : (strip 19 first len).Perm (project late)) :
    ∃ mask, (mask ∈ gate.masks ∨ mask = 0) ∧ ∃ flip : Bool,
      ∀ i ∈ alphabet g, (mask.testBit (i : Fin 25).val = true ↔
        if flip then i ∈ late else i ∉ late) := by
  let a := orderMask (alphabet g)
  let b := orderMask (remaining first len) &&& a
  let c := a ^^^ b
  have hcase : b = 0 ∨ c = 0 ∨ c ∈ gate.masks ∨ b ∈ gate.masks := by
    rw [hm]
    exact of_decide_eq_true hh
  have ht {i : Fin 25} (hi : i ∈ alphabet g) : b.testBit i.val = true ↔ i ∈ late := by
    have ha := (orderMask_testBit _ i).mpr hi
    change (orderMask (remaining first len) &&& a).testBit i.val = true ↔ _
    rw [Nat.testBit_land,show a.testBit i.val = true from ha,Bool.and_true,orderMask_testBit]
    have hper : (remaining first len).Perm ((project late).map mark19) := by
      simpa only [remaining,strip,List.map_map,Function.comp_def] using hp.map mark19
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

private theorem group_gate (r : LowGateRows.Row) {g : ℕ} (hg : g < 10) :
    ∃ gate ∈ r.gates, gate.alphabetCheck (alphabet g) = true ∧ gate.masks = groupMasks g := by
  have hi : g < r.gates.length := by rwa [r.mask_alphabet.1]
  have hall := List.all_eq_true.mp r.mask_alphabet.2
  rw [List.forall_mem_zipIdx'] at hall
  have hh := Bool.and_eq_true_iff.mp (hall g hi)
  exact ⟨r.gates[g],List.getElem_mem hi,hh.1,of_decide_eq_true hh.2⟩

/-- At low parameters, every anchored chronological order either has the
continuous-case flag or satisfies the candidate length bound by one checked forest. -/
theorem lower_or_ordered_of_row (z : Icc (1/4 : ℝ) S28.e27)
    (r : LowGateRows.Row) (hzr : r.data.Z.Contains (z:ℝ))
    {order : List (Fin 25)} (hcy : CyclicEndRemoval (List.finRange 25) order)
    (h₁ : order.idxOf 24 < order.idxOf 12) (h₂ : order.idxOf 12 < order.idxOf 0)
    {n : ℂ} (hn : ‖n‖ = 1) {K : Set ℂ} (x : ℕ → ℂ) (visit : Fin 25 → ℕ) (k : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (hv : ∀ i, visit i ≤ k) (ht : order.Pairwise (fun a b => visit a ≤ visit b))
    (hs : AtomicContacts z (branchAngles z).1 (branchAngles z).2 n K (fun i => x (visit i)))
    (hforest : ∀ f, m ≤ supportCost (legA z) (legB z) K
      (forestNormal z (branchAngles z).1 (branchAngles z).2 n f)) :
    (∃ d, consume config start (project order) = some d ∧ d.testBit 0 = true) ∨
      candidateMass z*m ≤ ∑ j ∈ Finset.range k, ‖x (j+1)-x j‖ := by
  obtain ⟨s,hs',cuts,u,hr,hu,hphase,hcons,hcuts⟩ := run_of_chronology hcy h₁ h₂
  rcases covered hs' hr hu hphase with hb | ⟨g,hg,hgc⟩
  · exact Or.inl ⟨u.node,hcons,hb⟩
  apply Or.inr
  obtain ⟨gate,hgate,hga,hgm⟩ := group_gate r hg
  apply r.data.mass_le_chain_of_projected_cuts z hzr r.valid hgate hn x visit k hm hv hs hforest
  intro j _
  obtain ⟨early,late,he,hE,hL⟩ := chronological_cut visit j ht
  have hp : project order = project early ++ project late := by
    rw [he,project,List.filter_append,List.map_append]
    rfl
  have hVisit (i : Fin 25) : i ∈ order := hcy.perm.mem_iff.mpr (List.mem_finRange i)
  have hlate (i : Fin 25) : i ∈ late ↔ j < visit i := by
    refine ⟨hL i,?_⟩
    intro hv
    have h := hVisit i
    rw [he,List.mem_append] at h
    exact h.resolve_left (fun he => (not_le.mpr hv) (hE i he))
  by_cases hk : (project early).length = 0
  · refine ⟨0,Or.inr rfl,false,?_⟩
    intro i hi
    have hmem := gate.alphabetCheck_sound hga i hi
    have hnot : sourceLabel i ∉ early := by
      intro h
      have ha := alphabet_sub g hmem
      have hz : (early.filter (fun i => decide (i ∈ alphabet19))).length = 0 := by
        simpa only [project,List.length_map] using hk
      have hh : sourceLabel i ∈ early.filter (fun i => decide (i ∈ alphabet19)) :=
        List.mem_filter.mpr ⟨h,decide_eq_true ha⟩
      simp [List.length_eq_zero_iff.mp hz] at hh
    have hh := hVisit (sourceLabel i)
    rw [he,List.mem_append] at hh
    have hlt := hL _ (hh.resolve_left hnot)
    simp [Nat.zero_testBit,not_le.mpr hlt]
  have hklen : (project early).length ≤ (project order).length := by simp [hp]
  obtain ⟨t,ht',htail⟩ := hcuts (project early).length (Nat.pos_of_ne_zero hk) hklen
  have htail' : (strip 19 t.first t.remaining).Perm (project late) := by simpa [hp] using htail
  obtain ⟨mask,hmask,flip,hcut⟩ := goodCut_sound hgm (hgc t ht') htail'
  refine ⟨mask,hmask,flip,?_⟩
  intro i hi
  simpa only [hlate,not_lt] using hcut (sourceLabel i) (gate.alphabetCheck_sound hga i hi)


/-- Discharge the finite families for the shortest extreme traversal itself.
The only alternative is an actual supported order with the continuous-case flag. -/
theorem shortest_lower_or_ordered_of_row (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4 : ℝ) < z) (hright : (z : ℝ) < S28.e27)
    (r : LowGateRows.Row) (hzr : r.data.Z.Contains (z:ℝ))
    {xs : List ℂ} (A : S28.Anchors xs) (hn : xs.Nodup)
    (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) {m : ℝ} (hm : 0 ≤ m)
    (hfloor : ∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} n) :
    candidateMass z*m ≤ chainLength xs ∨
      ∃ (pt : Fin 25 → ℂ) (order : List (Fin 25)) (d : ℕ),
        AtomicContacts z (branchAngles z).1 (branchAngles z).2 (cis A.angle) {x | x ∈ xs} pt ∧
        CyclicEndRemoval (List.finRange 25) order ∧
        (∀ i, pt i ∈ xs) ∧
        pt 24 = xs.get A.first ∧ pt 12 = xs.get A.middle ∧ pt 0 = xs.get A.last ∧
        order.Pairwise (fun i j => xs.idxOf (pt i) ≤ xs.idxOf (pt j)) ∧
        consume config start (project order) = some d ∧ d.testBit 0 = true := by
  classical
  have hparam : (z:ℝ) ∈ Ioo 0 1 :=
    ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  obtain ⟨pt,order,hpt,hmem,hcy,hF,hM,hT,h₁,h₂,ht,_⟩ := atomic_contacts_chronological A hparam
    (branchAngles z).1 (branchAngles z).2 (branch_label_angles_sorted z hleft hright) hn he hmin
  let x (i : ℕ) := xs.getD i 0
  let v (i : Fin 25) := xs.idxOf (pt i)
  let k := xs.length-1
  have hv' (i : Fin 25) : v i < xs.length := List.idxOf_lt_length (hmem i)
  have hv (i : Fin 25) : v i ≤ k := by have h := hv' i; omega
  have heq (i : Fin 25) : x (v i) = pt i := by
    simp only [x,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (hv' i),Option.getD_some]
    exact List.getElem_idxOf (hv' i)
  have hforest (f : Fin 10) := hfloor (forestNormal z (branchAngles z).1 (branchAngles z).2 (cis A.angle) f)
    (by rw [forestNormal,norm_mul,norm_cis,norm_cis,mul_one])
  have hpt' : AtomicContacts z (branchAngles z).1 (branchAngles z).2 (cis A.angle)
      {x | x ∈ xs} (fun i => x (v i)) := by simpa only [heq] using hpt
  rcases lower_or_ordered_of_row z r hzr hcy h₁ h₂ (norm_cis _) x v k hm hv ht hpt' hforest with
    ⟨d,hd,hbit⟩ | hl
  · exact Or.inr ⟨pt,order,d,hpt,hcy,hmem,hF,hM,hT,ht,hd,hbit⟩
  apply Or.inl
  have hxs : xs = (List.range (k+1)).map x := by
    apply List.ext_getElem
    · simp [k]
      have := A.first.isLt
      omega
    · intro i hi hj
      simp only [x,List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi,Option.getD_some]
  conv_rhs => rw [hxs,chainLength_range_map]
  exact hl

theorem shortest_lower_or_ordered (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4 : ℝ) < z) (hright : (z : ℝ) < S28.e27)
    (hz : (z:ℝ) ≤ 51/200)
    {xs : List ℂ} (A : S28.Anchors xs) (hn : xs.Nodup)
    (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) {m : ℝ} (hm : 0 ≤ m)
    (hfloor : ∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} n) :
    candidateMass z*m ≤ chainLength xs ∨
      ∃ (pt : Fin 25 → ℂ) (order : List (Fin 25)) (d : ℕ),
        AtomicContacts z (branchAngles z).1 (branchAngles z).2 (cis A.angle) {x | x ∈ xs} pt ∧
        CyclicEndRemoval (List.finRange 25) order ∧
        (∀ i, pt i ∈ xs) ∧
        pt 24 = xs.get A.first ∧ pt 12 = xs.get A.middle ∧ pt 0 = xs.get A.last ∧
        order.Pairwise (fun i j => xs.idxOf (pt i) ≤ xs.idxOf (pt j)) ∧
        consume config start (project order) = some d ∧ d.testBit 0 = true := by
  obtain ⟨r,hr⟩ := LowGateRows.exists_row z hz
  exact shortest_lower_or_ordered_of_row z hleft hright r hr A hn he hmin hm hfloor

end Bellman.SO2.S27.LowOrderCover
