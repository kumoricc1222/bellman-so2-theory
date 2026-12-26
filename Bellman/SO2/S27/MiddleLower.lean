import Bellman.SO2.S27.RefinementChronology
import Bellman.SO2.S27.ZeroTransferBound
import Bellman.SO2.S27.MiddleOrderCover
import Bellman.SO2.S27.LowExact
import Bellman.SO2.S27.RadiusCheck

namespace Bellman.SO2.S27
open Set OrderCover

namespace MiddleOrderCover
open FiniteGateFirstCell

private theorem goodCut_sound {g first len : ℕ} {gate : Gate} {late : List (Fin 25)}
    (hm : gate.masks = LowOrderCover.groupMasks g) (hh : goodCut first len g = true)
    (hp : (strip 25 first len).Perm (late.map Fin.val)) :
    ∃ mask, (mask ∈ gate.masks ∨ mask = 0) ∧ ∃ flip : Bool,
      ∀ i ∈ alphabet g, (mask.testBit (i : Fin 25).val = true ↔
        if flip then i ∈ late else i ∉ late) := by
  let a := orderMask (alphabet g)
  let b := orderMask (stripFin first len) &&& a
  let c := a ^^^ b
  have hcase : b = 0 ∨ c = 0 ∨ c ∈ gate.masks ∨ b ∈ gate.masks := by
    rw [hm]
    exact of_decide_eq_true hh
  have ht {i : Fin 25} (hi : i ∈ alphabet g) : b.testBit i.val = true ↔ i ∈ late := by
    have ha := (orderMask_testBit _ i).mpr hi
    change (orderMask (stripFin first len) &&& a).testBit i.val = true ↔ _
    rw [Nat.testBit_land,show a.testBit i.val = true from ha,Bool.and_true,orderMask_testBit]
    exact (finStrip_perm hp).mem_iff
  have hf {i : Fin 25} (hi : i ∈ alphabet g) : c.testBit i.val = true ↔ i ∉ late := by
    change (a ^^^ b).testBit i.val = true ↔ _
    rw [Nat.testBit_xor,show a.testBit i.val = true from (orderMask_testBit _ i).mpr hi]
    cases h : b.testBit i.val
    · have hnot : i ∉ late := fun hlate => Bool.noConfusion (h.symm.trans ((ht hi).mpr hlate))
      simp [hnot]
    · have hyes : i ∈ late := (ht hi).mp h
      simp [hyes]
  rcases hcase with h0 | h0 | h0 | h0
  · exact ⟨b,Or.inr h0,true,fun i hi => by simpa using ht hi⟩
  · exact ⟨c,Or.inr h0,false,fun i hi => by simpa using hf hi⟩
  · exact ⟨c,Or.inl h0,false,fun i hi => by simpa using hf hi⟩
  · exact ⟨b,Or.inl h0,true,fun i hi => by simpa using ht hi⟩

/-- The soundness of a common gate is uniform in its parameter cell and
in weak chronological ties between the labelled support points. -/
theorem common_lower (z : Icc (1/4 : ℝ) S28.e27) {r : GateRow} {gs : List Gate}
    (hz : r.Z.Contains (z:ℝ)) (hr : r.check gs = true) {g : ℕ} {G : Gate}
    (hG : G ∈ gs) (hA : G.alphabetCheck (alphabet g) = true) (hMask : G.masks = LowOrderCover.groupMasks g)
    {order : List (Fin 25)} (hcy : CyclicEndRemoval (List.finRange 25) order)
    (hcover : ∀ j, 0 < j → j ≤ order.length →
      ∃ f k, (strip 25 f k).Perm ((order.drop j).map Fin.val) ∧ goodCut f k g = true)
    {n : ℂ} (hn : ‖n‖ = 1) {K : Set ℂ} (x : ℕ → ℂ) (visit : Fin 25 → ℕ) (N : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (hv : ∀ i, visit i ≤ N) (ht : order.Pairwise (fun a b => visit a ≤ visit b))
    (hs : AtomicContacts z (branchAngles z).1 (branchAngles z).2 n K (fun i => x (visit i)))
    (hforest : ∀ f, m ≤ supportCost (legA z) (legB z) K
      (forestNormal z (branchAngles z).1 (branchAngles z).2 n f)) :
    candidateMass z*m ≤ ∑ j ∈ Finset.range N, ‖x (j+1)-x j‖ := by
  apply r.mass_le_chain_of_projected_cuts z hz hr hG hn x visit N hm hv hs hforest
  intro j _
  obtain ⟨early,late,he,hE,hL⟩ := chronological_cut visit j ht
  have hVisit (i : Fin 25) : i ∈ order := hcy.perm.mem_iff.mpr (List.mem_finRange i)
  have hlate (i : Fin 25) : i ∈ late ↔ j < visit i := by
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
  obtain ⟨f,k,hk,hgood⟩ := hcover early.length (List.length_pos_iff.mpr hnil) (by rw [he]; simp)
  rw [he,List.drop_left] at hk
  obtain ⟨b,hb,flip,hbit⟩ := goodCut_sound hMask hgood hk
  refine ⟨b,hb,flip,?_⟩
  intro i hi
  cases flip <;>
    simpa only [Bool.false_eq_true,if_true,if_false,hlate,not_lt] using
      hbit (sourceLabel i) (G.alphabetCheck_sound hA i hi)

end MiddleOrderCover


private theorem consume_same_refinement (late : Bool) (masks : Array (List ℕ))
    (s : ℕ) (order : List ℕ) :
    consume (refinementConfig late masks) s order = consume (refinementConfig late #[]) s order := by
  induction order generalizing s with
  | nil => rfl
  | cons i is ih =>
    have h : (refinementConfig late masks).next s i = (refinementConfig late #[]).next s i := rfl
    simp only [consume,h]
    cases (refinementConfig late #[]).next s i <;> simp [ih]

/-- Numeric gates on a common parameter cell. Each listed group comes
with the exact masks checked by the uniform order partition. -/
structure CommonCertificate where
  row : GateRow
  gates : List Gate
  checked : row.check gates = true
  group : ∀ g ∈ MiddleOrderCover.groups, ∃ w ∈ gates,
    w.alphabetCheck (FiniteGateFirstCell.alphabet g) = true ∧ w.masks = LowOrderCover.groupMasks g

/-- Finite forest gates and closed reachability for the exceptional
25-mark language on a single parameter cell. -/
structure RefinementCertificateFor (late : Bool) where
  row : GateRow
  gates : List Gate
  masks : Array (List ℕ)
  states : Array State
  checked : row.check gates = true
  count : gates.length = masks.size
  masksMatch : gates.zipIdx.all (fun (g,i) => decide (g.masks = masks[i]?.getD [])) = true
  covered : checkFast (refinementConfig late masks)
    (initial (refinementConfig late masks) refinementStart (List.range masks.size)) states = true

abbrev RefinementCertificate := RefinementCertificateFor false

/-- Once a cell has its common and exceptional arithmetic certificates,
its sharp lower bound follows for the original escape problem. -/
theorem exact_of_refinement_certificates (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4:ℝ) < z) (hright : (z:ℝ) < S28.e27)
    {r : TransferBox} (hz : r.Z.Contains (z:ℝ)) (hTransfer : r.check = true)
    (hLength : r.lengthCheck = true) (hProper : properZonotopeCheck r false = true)
    (C : CommonCertificate) (hC : C.row.Z.Contains (z:ℝ))
    (late : Bool) (E : RefinementCertificateFor late) (hE : E.row.Z.Contains (z:ℝ))
    (zero : late = true → ∃ (r₀ : TransferBox) (count : ℕ), r₀.Z.Contains (z:ℝ) ∧
        r₀.check = true ∧ 0 < count ∧ zeroTransferCheck r₀ count = true) :
    optimum z = length (candidate z) := by
  classical
  apply le_antisymm
  · exact sInf_le ⟨candidate z,candidate_escapes z,candidate_rectifiable z,rfl⟩
  apply le_sInf
  rintro l ⟨γ,hEsc,hRect,rfl⟩
  apply lower_of_finite_certificate z _ γ hRect hEsc
  intro xs hxs _ hm hfloor
  apply finite_lower_of_anchored z (r.lengthCheck_sound z hz hTransfer hLength).le _ xs hxs hm hfloor
  intro poly A hn hext hmin m hm hf
  have hparam : (z:ℝ) ∈ Ioo 0 1 :=
    ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  obtain ⟨pt,order,hpt,hmem,hcy,hF,hM,hT,h₁,h₂,ht,_⟩ := atomic_contacts_chronological A hparam
    (branchAngles z).1 (branchAngles z).2 (branch_label_angles_sorted z hleft hright) hn hext hmin
  rcases MiddleOrderCover.cover hcy h₁ h₂ with ⟨d,hd,hbit⟩ | hfinite
  · exact low_continuous_of_outer z hleft
      (orderedOuterBound_of_proper z (orderedProperBound_of_checked_row z hleft hz hTransfer hProper))
      poly A pt order d m hn hext hmin hm hf hpt hcy hmem hF hM hT ht hd hbit
  let x (i : ℕ) := poly.getD i 0
  let v (i : Fin 25) := poly.idxOf (pt i)
  let N := poly.length-1
  have hv' (i : Fin 25) : v i < poly.length := List.idxOf_lt_length (hmem i)
  have hv (i : Fin 25) : v i ≤ N := by have h := hv' i; omega
  have heq (i : Fin 25) : x (v i) = pt i := by
    simp only [x,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (hv' i),Option.getD_some]
    exact List.getElem_idxOf (hv' i)
  have hforest (f : Fin 10) := hf (forestNormal z (branchAngles z).1 (branchAngles z).2 (cis A.angle) f)
    (by rw [forestNormal,norm_mul,norm_cis,norm_cis,mul_one])
  have hpt' : AtomicContacts z (branchAngles z).1 (branchAngles z).2 (cis A.angle)
      {x | x ∈ poly} (fun i => x (v i)) := by simpa only [heq] using hpt
  have hpoly : poly = (List.range (N+1)).map x := by
    apply List.ext_getElem
    · simp [N]
      have := A.first.isLt
      omega
    · intro i hi hj
      simp only [x,List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi,Option.getD_some]
  have hchain : chainLength poly = ∑ j ∈ Finset.range N, ‖x (j+1)-x j‖ := by
    conv_lhs => rw [hpoly,chainLength_range_map]
  rw [hchain]
  rcases hfinite with hRef | ⟨g,hg,hCuts⟩
  · have useGate (hRun : consume (refinementConfig late #[]) refinementStart (order.map Fin.val) = some 0) :=
      refinement_lower_of_checked z hE E.checked late E.masks E.count E.masksMatch E.covered hcy
        ((consume_same_refinement late E.masks refinementStart (order.map Fin.val)).trans hRun)
        (by rfl) (norm_cis _) x v N hm hv ht hpt' hforest
    cases hlate : late
    · exact useGate (hlate ▸ hRef)
    · obtain ⟨hcore,hSplit⟩ := refinement_chronology order v
        (fun i => hcy.perm.mem_iff.mpr (List.mem_finRange i)) ht hRef
      rcases hSplit with hRun | ⟨hg,he⟩
      · exact useGate (hlate ▸ hRun)
      · obtain ⟨r₀,count,hZ,htr,hc,hzero⟩ := zero hlate
        have hw := zero_transfer_outer z hleft hright hZ htr hc hzero A pt hn hext hmin
          hpt hmem hF hM hT hg he
        exact (geometric_lower_of_supported_outer z hleft A pt hn hext hmin hm hf hpt hcy hmem
          hF hM hT ht hcore hw).trans_eq hchain
  · obtain ⟨w,hw,ha,hMasks⟩ := C.group g hg
    exact MiddleOrderCover.common_lower z hC C.checked hw ha hMasks hcy hCuts (norm_cis _)
      x v N hm hv ht hpt' hforest

theorem exact_of_middle_certificates (z : Icc (1/4 : ℝ) S28.e27)
    (hleft : (1/4:ℝ) < z) (hright : (z:ℝ) < S28.e27)
    {r : TransferBox} (hz : r.Z.Contains (z:ℝ)) (hTransfer : r.check = true)
    (hLength : r.lengthCheck = true) (hProper : properZonotopeCheck r false = true)
    (C : CommonCertificate) (hC : C.row.Z.Contains (z:ℝ))
    (E : RefinementCertificate) (hE : E.row.Z.Contains (z:ℝ)) :
    optimum z = length (candidate z) :=
  exact_of_refinement_certificates z hleft hright hz hTransfer hLength hProper C hC false E hE
    (fun h => by cases h)

end Bellman.SO2.S27
