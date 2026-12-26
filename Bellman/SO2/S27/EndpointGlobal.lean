import Bellman.SO2.S27.CollapsedChronology
import Bellman.SO2.S27.EndpointOrder
import Bellman.SO2.S27.EndpointForce
import Bellman.SO2.S27.LowerReduction
import Mathlib.Data.List.Enum

namespace Bellman.SO2.S27
open Set FiniteGateFirstCell
open scoped ENNReal

private theorem exactMasks_checked : (0::EndpointOrder.exactMasks).all exactLeftCheck = true := by
  decide +kernel

private theorem endpoint_nonzero_label {z l q : ℝ} {n : ℂ} (u : AtomicSource)
    (h : sourceForce z l q n leftWeight leftC u ≠ 0) : sourceLabel u ∈ EndpointOrder.alphabet11 := by
  cases u with
  | inl fi =>
    rcases fi with ⟨f,i⟩
    fin_cases f <;> first | (fin_cases i <;> decide) |
      (exfalso; apply h; simp [sourceForce,leftWeight,relativeWeight])
  | inr i => fin_cases i <;> decide

private theorem first_row_matches : gates0.length = 10 ∧ gates0.zipIdx.all (fun (g,i) =>
    g.alphabetCheck (FiniteGateFirstCell.alphabet i) && decide (g.masks = LowOrderCover.groupMasks i)) = true := by
  decide +kernel

private theorem endpoint_chain_lower (z : Icc (1/4 : ℝ) S28.e27) (hz : (z:ℝ) = 1/4)
    {order : List (Fin 25)} (hcy : CyclicEndRemoval (List.finRange 25) order)
    (h₁ : order.idxOf 24 < order.idxOf 12) (h₂ : order.idxOf 12 < order.idxOf 0)
    {n : ℂ} (hn : ‖n‖ = 1) {K : Set ℂ} (x : ℕ → ℂ) (visit : Fin 25 → ℕ) (k : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (hv : ∀ i, visit i ≤ k) (ht : order.Pairwise (fun a b => visit a ≤ visit b))
    (hs : AtomicContacts z (branchAngles z).1 (branchAngles z).2 n K (fun i => x (visit i)))
    (hforest : ∀ f, m ≤ supportCost (legA z) (legB z) K
      (forestNormal z (branchAngles z).1 (branchAngles z).2 n f)) :
    candidateMass z*m ≤ ∑ j ∈ Finset.range k, ‖x (j+1)-x j‖ := by
  obtain ⟨g,hg,hcuts⟩ := EndpointOrder.endpoint_order_covered hcy h₁ h₂ visit ht
  by_cases h10 : g = 10
  · subst g
    have hparam : (z:ℝ) ∈ Icc 0 1 := by rw [hz]; norm_num
    let l := (branchAngles z).1
    let q := (branchAngles z).2
    rw [leftMass_eq z hz,← sum_leftWeight]
    apply finite_mass_le_traversal hparam x visit k m hs leftWeight leftWeight_nonneg leftC hv hforest
    intro j _
    obtain ⟨mask,hmask,flip,he⟩ := hcuts j
    have he' := prefixForce_agrees (z := (z:ℝ)) (l := l) (q := q) n leftWeight leftC visit j mask flip
      (fun i hi => he _ (endpoint_nonzero_label i hi))
    have hup : ‖prefixForce (z:ℝ) l q n leftWeight leftC mask‖ ≤ 1 := by
      have hin : mask ∈ 0::EndpointOrder.exactMasks := by
        simpa [EndpointOrder.masks,or_comm] using hmask
      have hc := List.all_eq_true.mp exactMasks_checked mask hin
      rw [hz]
      exact exact_left_cut hn l q hc
    rw [he'] at hup
    cases flip
    · exact hup
    · let c := sourceForce (z:ℝ) l q n leftWeight leftC
      change ‖∑ i ∈ Finset.univ.filter (fun i => j < visit (sourceLabel i)), c i‖ ≤ 1 at hup
      have hb : ∑ i, c i = 0 := finite_force_balance hparam l q n leftWeight leftC
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun i => visit (sourceLabel i) ≤ j)] at hb
      simp only [not_le] at hb
      change ‖∑ i ∈ Finset.univ.filter (fun i => visit (sourceLabel i) ≤ j), c i‖ ≤ 1
      rw [eq_neg_of_add_eq_zero_left hb,norm_neg]
      exact hup
  · have hi : g < gates0.length := by rw [first_row_matches.1]; omega
    let gate := gates0[g]
    have hmem : gate ∈ gates0 := List.getElem_mem hi
    have hall := List.all_eq_true.mp first_row_matches.2
    rw [List.forall_mem_zipIdx'] at hall
    obtain ⟨ha,hmm⟩ := Bool.and_eq_true_iff.mp (hall g hi)
    have hmask : gate.masks = LowOrderCover.groupMasks g := of_decide_eq_true hmm
    have hz' : row0.Z.Contains (z:ℝ) := by rw [hz]; norm_num [row0,RationalInterval.Contains]
    apply row0.mass_le_chain_of_projected_cuts z hz' checked0 hmem hn x visit k hm hv hs hforest
    intro j _
    obtain ⟨mask,hM,flip,he⟩ := hcuts j
    simp only [EndpointOrder.alphabet,EndpointOrder.masks,h10,if_false] at he hM
    rw [← hmask] at hM
    exact ⟨mask,hM,flip,fun i hi => he _ (gate.alphabetCheck_sound ha i hi)⟩

private theorem endpoint_anchored_lower (z : Icc (1/4 : ℝ) S28.e27) (hz : (z:ℝ) = 1/4)
    {xs : List ℂ} (A : S28.Anchors xs) (hn : xs.Nodup)
    (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys) {m : ℝ} (hm : 0 ≤ m)
    (hfloor : ∀ n : ℂ, ‖n‖ = 1 → m ≤ supportCost (legA z) (legB z) {x | x ∈ xs} n) :
    candidateMass z*m ≤ chainLength xs := by
  obtain ⟨pt,order,hpt,hmem,hcy,_,_,_,h₁,h₂,ht⟩ := collapsed_contacts_chronological A z hz hn he hmin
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
  have hl := endpoint_chain_lower z hz hcy h₁ h₂ (norm_cis _) x v k hm hv ht hpt' hforest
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

private theorem radical_lt_one : (3*Real.sqrt 2-Real.sqrt 6)/2 < 1 := by
  have ha : Real.sqrt 2 ≤ (10:ℝ)/7 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num)
  have hb : (12:ℝ)/5 ≤ Real.sqrt 6 :=
    (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]; norm_num)
  linarith only [ha,hb]

/-- Global optimality at 30 degrees over all rectifiable escape curves. -/
theorem candidate_optimal_at_left (z : Icc (1/4 : ℝ) S28.e27) (hz : (z:ℝ) = 1/4) :
    EscapesAt z (candidate z) ∧
      ∀ γ, Rectifiable γ → EscapesAt z γ → length (candidate z) ≤ length γ := by
  refine ⟨candidate_escapes z,fun γ hr he => ?_⟩
  have hh := candidate_length_at_left z hz
  rw [length_candidate,length_eq_radius_mul_mass,S28.radius] at hh
  have hsmall : legA z*legB z*candidateMass z ≤ 1 := by
    have h := (congrArg ENNReal.toReal hh).le
    by_cases hpos : 0 ≤ legA z*legB z*candidateMass z
    · rw [ENNReal.toReal_ofReal hpos] at h
      by_cases hpos' : 0 ≤ (3*Real.sqrt 2-Real.sqrt 6)/2
      · rw [ENNReal.toReal_ofReal hpos'] at h
        exact h.trans radical_lt_one.le
      · rw [ENNReal.ofReal_of_nonpos (not_le.mp hpos').le,ENNReal.toReal_zero] at h
        exact h.trans zero_le_one
    · exact (not_le.mp hpos).le.trans zero_le_one
  apply lower_of_finite_certificate z _ γ hr he
  intro xs hxs m hm hf
  exact finite_lower_of_anchored z hsmall (endpoint_anchored_lower z hz) xs hxs hm hf

/-- The exact SO(2) escape value at the common 30-degree endpoint. -/
theorem exact_at_left (z : Icc (1/4 : ℝ) S28.e27) (hz : (z:ℝ) = 1/4) :
    optimum z = ENNReal.ofReal ((3*Real.sqrt 2-Real.sqrt 6)/2) := by
  rw [← candidate_length_at_left z hz]
  have ha := candidate_optimal_at_left z hz
  apply le_antisymm
  · exact sInf_le ⟨candidate z,ha.1,candidate_rectifiable z,rfl⟩
  · apply le_sInf
    rintro l ⟨γ,he,hr,rfl⟩
    exact ha.2 γ hr he

end Bellman.SO2.S27
