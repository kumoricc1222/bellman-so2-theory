import Bellman.SO2.S28.MiddleCut

namespace Bellman.SO2.S28

open Set

private theorem selected_complement {k : ℕ} (p q : ℝ) (use : Fin (k+1) → Bool) :
    (fun i => meshWeight p q k - selectMass p q use i) =
      selectMass p q (fun i => !use i) := by
  funext i
  cases h : use i <;> simp [selectMass,h]

theorem initial_prefix_norm_le (z : Icc e27 S29.e28)
    (hpq : (branchAngles z).1 < (branchAngles z).2) {k f m cut : ℕ}
    (visit : ForceSource k → ℕ) (h : MeshBarriers f m visit) (hcut : cut < f)
    (he : visit (.inl 5) ≤ cut) (hx : visit (.inl 6) ≤ cut) {n : ℂ} (hn : ‖n‖ = 1) :
    let p := (branchAngles z).1
    let q := (branchAngles z).2
    let τ := lateWeight z p q f visit
    ‖∑ i ∈ Finset.univ.filter (fun i => visit i ≤ cut),
      meshLoad z p q n (forestMass z p q-splitMass q+τ) (splitMass q-τ) (splitMass q) k i‖ ≤ 1 := by
  let p := (branchAngles z).1
  let q := (branchAngles z).2
  let c := splitMass q
  let Λ := forestMass z p q
  let l (i : Fin (k+1)) := decide (visit (.inr (0,i,0)) ≤ cut)
  let x (i : Fin (k+1)) := decide (visit (.inr (1,i,1)) ≤ cut)
  let y (i : Fin (k+1)) := decide (visit (.inr (0,i,2)) ≤ cut)
  let late (i : Fin (k+1)) := decide (f < visit (.inr (0,i,2)))
  let between (i : Fin (k+1)) := decide (cut < visit (.inr (0,i,2)) ∧ visit (.inr (0,i,2)) ≤ f)
  let τ := lateWeight z p q f visit
  let t (i : Fin (k+1)) := meshMidpoint p q k i.val
  have hcm := hcut.trans h.before
  have hz := e27_e28_subset_parameterBand z.2
  have h0 : ¬ visit (.inl 0) ≤ cut := by rw [h.first]; exact not_le.mpr hcut
  have h1 : ¬ visit (.inl 1) ≤ cut := by rw [h.middle]; exact not_le.mpr hcm
  have h2 : ¬ visit (.inl 2) ≤ cut := not_le.mpr (hcm.trans_le h.last)
  have h3 : ¬ visit (.inl 3) ≤ cut := not_le.mpr (hcm.trans_le h.finalE)
  have h4 : ¬ visit (.inl 4) ≤ cut := not_le.mpr (hcm.trans_le h.finalX)
  have ha01 (i : Fin (k+1)) : cut < visit (.inr (0,i,1)) := hcm.trans_le (h.arcs 0 i 1)
  have ha10 (i : Fin (k+1)) : cut < visit (.inr (1,i,0)) := hcm.trans_le (h.arcs 1 i 0)
  have ha12 (i : Fin (k+1)) : cut < visit (.inr (1,i,2)) := hcm.trans_le (h.arcs 1 i 2)
  change ‖∑ i ∈ Finset.univ.filter (fun i => visit i ≤ cut),
      meshLoad z p q n (Λ-c+τ) (c-τ) c k i‖ ≤ 1
  rw [mesh_prefix_norm_in_frame _ _ _ hn,mesh_prefix_expansion hz]
  simp only [cutAtom,h0,h1,h2,h3,h4,he,hx,if_true,if_false,add_zero,zero_add,
    cutArc_empty p q visit cut 0 1 (atomB z) ha01,
    cutArc_empty p q visit cut 1 0 1 ha10,cutArc_empty p q visit cut 1 2 (atomA z) ha12,sub_zero]
  have hτ : τ = legA z*∑ i, selectMass p q late i := by simp [τ,lateWeight,selectMass,late]
  have htail := clean_initial_identity hz (congrArg Prod.fst (branchAngles_spec z).2)
    (fun _ : Fin (k+1) => meshWeight p q k) t (selectMass p q l) (selectMass p q x)
    (selectMass p q y) (selectMass p q late) (sum_meshChords p q k)
  rw [← hτ, selected_complement p q x] at htail
  have hbetween : (fun i => meshWeight p q k - selectMass p q y i - selectMass p q late i) =
      selectMass p q between := by
    funext i
    by_cases hi : visit (.inr (0,i,2)) ≤ cut
    · have hf : visit (.inr (0,i,2)) ≤ f := hi.trans hcut.le
      simp [selectMass,y,late,between,hi,hf,not_lt.mpr hi,not_lt.mpr hf]
    · by_cases hf : f < visit (.inr (0,i,2))
      · simp [selectMass,y,late,between,hi,hf,not_le.mpr hf]
      · simp [selectMass,y,late,between,hi,hf,lt_of_not_ge hi,le_of_not_gt hf]
  rw [hbetween] at htail
  have hnorm := clean_mesh_initial z hpq l (fun i => !x i) between late (fun i hi =>
    decide_eq_false (not_lt_of_ge ((of_decide_eq_true hi).2)))
  dsimp only at hnorm
  rw [← norm_neg]
  convert hnorm using 2
  rw [← htail]
  change -(-((Λ-c+τ) • atomA z) + (c-τ) • atomB z +
    (chosen (selectMass p q l) t 1 - chosen (selectMass p q y) t (atomA z) +
      chosen (selectMass p q x) t (atomB z))) = _
  abel

theorem terminal_suffix_norm_le (z : Icc e27 S29.e28)
    (hpq : (branchAngles z).1 < (branchAngles z).2) {k f m cut : ℕ}
    (visit : ForceSource k → ℕ) (h : MeshBarriers f m visit) (hcut : m ≤ cut)
    (ht : cut < visit (.inl 2)) (he : cut < visit (.inl 3)) (hx : cut < visit (.inl 4))
    {n : ℂ} (hn : ‖n‖ = 1) :
    let p := (branchAngles z).1
    let q := (branchAngles z).2
    let τ := lateWeight z p q f visit
    ‖∑ i ∈ Finset.univ.filter (fun i => visit i ≤ cut),
      meshLoad z p q n (forestMass z p q-splitMass q+τ) (splitMass q-τ) (splitMass q) k i‖ ≤ 1 := by
  let p := (branchAngles z).1
  let q := (branchAngles z).2
  let c := splitMass q
  let Λ := forestMass z p q
  let τ := lateWeight z p q f visit
  let t (i : Fin (k+1)) := meshMidpoint p q k i.val
  let after : ForceSource k → ℕ := fun i => if cut < visit i then 0 else 1
  let hyp (i : Fin (k+1)) := decide (visit (.inr (1,i,0)) ≤ cut)
  let x (i : Fin (k+1)) := decide (visit (.inr (0,i,1)) ≤ cut)
  let y (i : Fin (k+1)) := decide (visit (.inr (1,i,2)) ≤ cut)
  have hz := e27_e28_subset_parameterBand z.2
  have haf : f ≤ cut := h.before.le.trans hcut
  have af (i) : after i ≤ 0 ↔ cut < visit i := by simp [after]
  have hf : ¬ after (.inl 0) ≤ 0 := not_le.mpr (by
    rw [show after (.inl 0) = 1 by simp [after,h.first,not_lt_of_ge haf]]; decide)
  have h1 : ¬ after (.inl 1) ≤ 0 := by rw [af,h.middle]; exact not_lt_of_ge hcut
  have h5 : ¬ after (.inl 5) ≤ 0 := by rw [af]; exact not_lt_of_ge (h.initialE.trans haf)
  have h6 : ¬ after (.inl 6) ≤ 0 := by rw [af]; exact not_lt_of_ge (h.initialX.trans haf)
  have ha00 (i : Fin (k+1)) : 0 < after (.inr (0,i,0)) :=
    lt_of_not_ge ((af _).not.mpr (not_lt_of_ge ((show _ ≤ f from h.arcs 0 i 0).trans haf)))
  have ha02 (i : Fin (k+1)) : 0 < after (.inr (0,i,2)) :=
    lt_of_not_ge ((af _).not.mpr (not_lt_of_ge ((show _ ≤ m from h.arcs 0 i 2).trans hcut)))
  have ha11 (i : Fin (k+1)) : 0 < after (.inr (1,i,1)) :=
    lt_of_not_ge ((af _).not.mpr (not_lt_of_ge ((show _ ≤ f from h.arcs 1 i 1).trans haf)))
  change ‖∑ i ∈ Finset.univ.filter (fun i => visit i ≤ cut),
      meshLoad z p q n (Λ-c+τ) (c-τ) c k i‖ ≤ 1
  rw [mesh_prefix_norm_in_frame _ _ _ hn]
  have hc (i : ForceSource k) : ¬ visit i ≤ cut ↔ after i ≤ 0 := by rw [af,not_le]
  have hbal := mesh_load_balance (show 0 ≤ (z : ℝ) by linarith only [hz.1])
    (show (z : ℝ) ≤ 1 by linarith only [hz.2]) p q 1 (Λ-c+τ) (c-τ) c k
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : ForceSource k => visit i ≤ cut)] at hbal
  simp only [hc] at hbal
  rw [eq_neg_of_add_eq_zero_left hbal,norm_neg,mesh_prefix_expansion hz]
  simp only [cutAtom,hf,h1,h5,h6,(af _).2 ht,(af _).2 he,(af _).2 hx,if_true,if_false,
    zero_add,add_zero,cutArc_empty p q after 0 0 0 1 ha00,
    cutArc_empty p q after 0 0 2 (atomA z) ha02,cutArc_empty p q after 0 1 1 (atomB z) ha11]
  have hcArc (σ : Fin 2) (j : Fin 3) (v : ℂ) :
      cutArc p q after 0 σ j v = chosen (fun i => meshWeight p q k -
        selectMass p q (fun i => decide (visit (.inr (σ,i,j)) ≤ cut)) i) t v := by
    unfold cutArc
    congr 1
    funext i
    by_cases hi : visit (.inr (σ,i,j)) ≤ cut
    · simp [selectMass,af,hi,not_lt_of_ge hi]
    · simp [selectMass,af,hi,lt_of_not_ge hi]
  have htail := clean_terminal_identity hz (congrArg Prod.fst (branchAngles_spec z).2)
    (fun _ : Fin (k+1) => meshWeight p q k) t (selectMass p q hyp) (selectMass p q x)
    (selectMass p q y) τ (sum_meshChords p q k)
  have hnorm := clean_mesh_terminal z hpq hyp x y
  convert hnorm using 2
  rw [← htail]
  simp only [hcArc,neg_smul]
  have hmass : ((Λ-c+τ-c : ℝ) : ℂ) = ((Λ-2*c+τ : ℝ) : ℂ) := by congr 1; ring
  rw [hmass]
  abel

end Bellman.SO2.S28
