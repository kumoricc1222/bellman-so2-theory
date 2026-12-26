import Bellman.SO2.S28.ProperMeshBound

namespace Bellman.SO2.S28
open Set

def initialMask (E X : Bool) : ℕ := (if E then 1 else 0)+(if X then 2 else 0)
def terminalMask (X E T : Bool) : ℕ :=
  (if X then 1 else 0)+(if E then 2 else 0)+(if T then 4 else 0)

theorem initial_mask_force (z c Λ τ : ℝ) (E X : Bool) :
    sideBase z c Λ true (initialMask E X)+τ • sideSlope z c Λ true (initialMask E X) =
      (if E then (Λ-c+τ) • axisA z else 0) -
      (if X then (c-τ) • axisB z else 0) := by
  cases E <;> cases X <;>
    norm_num [sideBase,sideSlope,initialMask,initialAtomValues,atomValueSum,
      add_smul,sub_smul,smul_neg] <;> abel

theorem terminal_mask_force (z c Λ τ : ℝ) (X E T : Bool) :
    sideBase z c Λ false (terminalMask X E T)+τ • sideSlope z c Λ false (terminalMask X E T) =
      (if T then (Λ-2*c+τ) • normalFrame z else 0) +
      (if E then (c-τ) • axisA z else 0) -
      (if X then (Λ-c+τ) • axisB z else 0) := by
  cases X <;> cases E <;> cases T <;>
    norm_num [sideBase,sideSlope,terminalMask,terminalAtomValues,atomValueSum,
      add_smul,sub_smul,smul_neg] <;> abel

theorem initial_mask_lt (E X : Bool) (h : E = false ∨ X = false) :
    initialMask E X < 3 := by cases E <;> cases X <;> simp_all [initialMask]

theorem terminal_mask_lt (X E T : Bool) (h : X = false ∨ E = false ∨ T = false) :
    terminalMask X E T < 7 := by cases X <;> cases E <;> cases T <;> simp_all [terminalMask]

private def selected {k : ℕ} (visit : ForceSource k → ℕ) (cut : ℕ) (σ : Fin 2) (j : Fin 3) :
    Finset (Fin (k+1)) := Finset.univ.filter (fun i => visit (.inr (σ,i,j)) ≤ cut)

private theorem arcOn_selected {k : ℕ} (p q : ℝ) (visit : ForceSource k → ℕ) (cut : ℕ)
    (σ : Fin 2) (j : Fin 3) (D N : ℂ) :
    arcOn p q (selected visit cut σ j) (D*N) = cutArc p q visit cut σ j D*N := by
  simp only [arcOn,selected,cutArc,chosen,Finset.sum_filter,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : visit (.inr (σ,i,j)) ≤ cut <;>
    simp [selectMass,hi,Complex.real_smul,mul_assoc]

private theorem arcOn_neg {k : ℕ} (p q : ℝ) (s : Finset (Fin (k+1))) (D : ℂ) :
    arcOn p q s (-D) = -arcOn p q s D := by
  simp [arcOn,Finset.sum_neg_distrib]

structure RowFits (r : ProperRow) (bs : ForceBoxes) (z : ℝ) (c Λ p q : ℝ) : Prop where
  parameters : z ∈ parameterBand
  constants : bs.Contains z c Λ
  midpoint : r.midpointCheck = true
  checked : r.properForcesWith bs = true
  hpq : p < q
  width : q-p ≤ Real.pi/2
  left : (r.pBox.lo : ℝ) ≤ p
  right : q ≤ (r.qBox.hi : ℝ)

theorem proper_initial_prefix_le (z : Icc e27 S29.e28) {r : ProperRow} {bs : ForceBoxes}
    (hrow : RowFits r bs z (splitMass (branchAngles z).2)
      (forestMass z (branchAngles z).1 (branchAngles z).2) (branchAngles z).1 (branchAngles z).2)
    {k f m cut : ℕ} (visit : ForceSource k → ℕ) (h : MeshBarriers f m visit)
    (hcut : cut < f) (hproper : cut < visit (.inl 5) ∨ cut < visit (.inl 6))
    (hfine : ((branchAngles z).2-(branchAngles z).1)/((k:ℝ)+1) ≤ 1/720000)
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
  let w := meshWeight p q k
  let E := decide (visit (.inl 5) ≤ cut)
  let X := decide (visit (.inl 6) ≤ cut)
  let hyp := selected visit cut 0 0
  let hor := selected visit cut 1 1
  let ver := selected visit cut 0 2
  let late := Finset.univ.filter (fun i : Fin (k+1) => f < visit (.inr (0,i,2)))
  have hτ : τ = legA z*(∑ _ ∈ late,w) := by simp only [τ,lateWeight,late,w,Finset.sum_filter]
  have ha := Real.sqrt_nonneg (1-(z:ℝ))
  have hw := meshWeight_nonneg hrow.hpq.le hrow.width k
  have hnonneg : 0 ≤ τ := by rw [hτ]; exact mul_nonneg ha (Finset.sum_nonneg fun _ _ => hw)
  have hτu : τ+legA z*(∑ _ ∈ ver,w) ≤ legA z*(q-p) := by
    rw [hτ,←mul_add]
    apply mul_le_mul_of_nonneg_left _ ha
    have hdis : Disjoint late ver := Finset.disjoint_left.mpr fun i hL hV =>
      (not_le.mpr (Finset.mem_filter.mp hL).2) ((Finset.mem_filter.mp hV).2.trans hcut.le)
    rw [← Finset.sum_union hdis]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hw)).trans
      (by simpa only [w,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one] using meshWeight_total_le hrow.hpq.le k)
  have hmask : initialMask E X < 3 := initial_mask_lt E X (hproper.imp
    (fun he => decide_eq_false (not_le.mpr he)) (fun hx => decide_eq_false (not_le.mpr hx)))
  have hproperBound := r.meshForce_le bs hrow.parameters hrow.constants hrow.midpoint hrow.checked
    hrow.hpq hrow.width hrow.left hrow.right true (initialMask E X) hmask τ hnonneg
    hyp hor ver hτu hfine
  change ‖∑ i ∈ Finset.univ.filter (fun i => visit i ≤ cut),
      meshLoad z p q n (Λ-c+τ) (c-τ) c k i‖ ≤ 1
  rw [mesh_prefix_norm_in_frame _ _ _ hn,mesh_prefix_expansion hrow.parameters]
  have hcm := hcut.trans h.before
  have h0 : ¬ visit (.inl 0) ≤ cut := by rw [h.first]; exact not_le.mpr hcut
  have h1 : ¬ visit (.inl 1) ≤ cut := by rw [h.middle]; exact not_le.mpr hcm
  have h2 : ¬ visit (.inl 2) ≤ cut := not_le.mpr (hcm.trans_le h.last)
  have h3 : ¬ visit (.inl 3) ≤ cut := not_le.mpr (hcm.trans_le h.finalE)
  have h4 : ¬ visit (.inl 4) ≤ cut := not_le.mpr (hcm.trans_le h.finalX)
  have ha01 (i : Fin (k+1)) : cut < visit (.inr (0,i,1)) := hcm.trans_le (h.arcs 0 i 1)
  have ha10 (i : Fin (k+1)) : cut < visit (.inr (1,i,0)) := hcm.trans_le (h.arcs 1 i 0)
  have ha12 (i : Fin (k+1)) : cut < visit (.inr (1,i,2)) := hcm.trans_le (h.arcs 1 i 2)
  simp only [cutAtom,h0,h1,h2,h3,h4,if_false,zero_add,
    cutArc_empty p q visit cut 0 1 (atomB z) ha01,
    cutArc_empty p q visit cut 1 0 1 ha10,cutArc_empty p q visit cut 1 2 (atomA z) ha12,sub_zero]
  have hscaled (W : ℂ) : ‖W‖ = ‖(-W)*normalFrame z‖ := by
    simp only [norm_mul,norm_neg,norm_normalFrame hrow.parameters,mul_one]
  rw [hscaled]
  convert hproperBound using 2
  rw [properMeshForce,initial_mask_force,arcOn_neg,arcOn_neg]
  have hA (C : ℝ) : (C • atomA z)*normalFrame z = C • axisA z := by
    rw [Complex.real_smul,mul_assoc,(normalized_atoms hrow.parameters).1,Complex.real_smul]
  have hB (C : ℝ) : (C • atomB z)*normalFrame z = C • axisB z := by
    rw [Complex.real_smul,mul_assoc,(normalized_atoms hrow.parameters).2,Complex.real_smul]
  have hN := arcOn_selected p q visit cut 0 0 1 (normalFrame z)
  rw [one_mul] at hN
  rw [show hyp = selected visit cut 0 0 from rfl] at *
  rw [hN,show arcOn p q hor (axisB z) = _ from (normalized_atoms hrow.parameters).2 ▸
    arcOn_selected p q visit cut 1 1 (atomB z) (normalFrame z),
    show arcOn p q ver (axisA z) = _ from (normalized_atoms hrow.parameters).1 ▸
    arcOn_selected p q visit cut 0 2 (atomA z) (normalFrame z)]
  by_cases he : visit (.inl 5) ≤ cut <;> by_cases hx : visit (.inl 6) ≤ cut <;>
    simp only [E,X,he,hx,decide_true,decide_false,Bool.true_eq_false,Bool.false_eq_true,
      if_true,if_false,Complex.ofReal_zero,zero_add,sub_zero,neg_mul,add_mul,sub_mul,zero_mul,
      hA,hB] <;> abel


theorem proper_terminal_suffix_le (z : Icc e27 S29.e28) {r : ProperRow} {bs : ForceBoxes}
    (hrow : RowFits r bs z (splitMass (branchAngles z).2)
      (forestMass z (branchAngles z).1 (branchAngles z).2) (branchAngles z).1 (branchAngles z).2)
    {k f m cut : ℕ} (visit : ForceSource k → ℕ) (h : MeshBarriers f m visit)
    (hcut : m ≤ cut) (hproper : visit (.inl 4) ≤ cut ∨ visit (.inl 3) ≤ cut ∨ visit (.inl 2) ≤ cut)
    (hfine : ((branchAngles z).2-(branchAngles z).1)/((k:ℝ)+1) ≤ 1/720000)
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
  let w := meshWeight p q k
  let after : ForceSource k → ℕ := fun i => if cut < visit i then 0 else 1
  let E := decide (cut < visit (.inl 3))
  let X := decide (cut < visit (.inl 4))
  let T := decide (cut < visit (.inl 2))
  let hyp := selected after 0 1 0
  let hor := selected after 0 0 1
  let ver := selected after 0 1 2
  let late := Finset.univ.filter (fun i : Fin (k+1) => f < visit (.inr (0,i,2)))
  have hτ : τ = legA z*(∑ _ ∈ late,w) := by simp only [τ,lateWeight,late,w,Finset.sum_filter]
  have hw := meshWeight_nonneg hrow.hpq.le hrow.width k
  have ha := Real.sqrt_nonneg (1-(z:ℝ))
  have hnonneg : 0 ≤ τ := by rw [hτ]; exact mul_nonneg ha (Finset.sum_nonneg fun _ _ => hw)
  have hτu : τ ≤ legA z*(q-p) := by
    rw [hτ]
    apply mul_le_mul_of_nonneg_left _ ha
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hw)).trans
      (by simpa only [w,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one] using meshWeight_total_le hrow.hpq.le k)
  have hmask : terminalMask X E T < 7 := terminal_mask_lt X E T (hproper.imp
    (fun hx => decide_eq_false (not_lt.mpr hx))
    (Or.imp (fun he => decide_eq_false (not_lt.mpr he)) (fun ht => decide_eq_false (not_lt.mpr ht))))
  have hproperBound := r.meshForce_le bs hrow.parameters hrow.constants hrow.midpoint hrow.checked
    hrow.hpq hrow.width hrow.left hrow.right false (terminalMask X E T) hmask τ hnonneg
    hyp hor ver (by simpa using hτu) hfine
  have hz := hrow.parameters
  have haf : f ≤ cut := h.before.le.trans hcut
  have af (i) : after i ≤ 0 ↔ cut < visit i := by simp [after]
  have hf : ¬ after (.inl 0) ≤ 0 := by rw [af,h.first]; exact not_lt_of_ge haf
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
  simp only [cutAtom,hf,h1,h5,h6,if_false,zero_add,add_zero,cutArc_empty p q after 0 0 0 1 ha00,
    cutArc_empty p q after 0 0 2 (atomA z) ha02,cutArc_empty p q after 0 1 1 (atomB z) ha11]
  have hscaled (W : ℂ) : ‖W‖ = ‖W*normalFrame z‖ := by
    simp only [norm_mul,norm_normalFrame hz,mul_one]
  rw [hscaled]
  convert hproperBound using 2
  rw [properMeshForce,terminal_mask_force,arcOn_neg,arcOn_neg]
  have hA (C : ℝ) : (C • atomA z)*normalFrame z = C • axisA z := by
    rw [Complex.real_smul,mul_assoc,(normalized_atoms hz).1,Complex.real_smul]
  have hB (C : ℝ) : (C • atomB z)*normalFrame z = C • axisB z := by
    rw [Complex.real_smul,mul_assoc,(normalized_atoms hz).2,Complex.real_smul]
  have hN := arcOn_selected p q after 0 1 0 1 (normalFrame z)
  rw [one_mul] at hN
  have hmass : Λ-c+τ-c = Λ-2*c+τ := by ring
  rw [show hyp = selected after 0 1 0 from rfl] at *
  rw [hN,show arcOn p q hor (axisB z) = _ from (normalized_atoms hz).2 ▸
    arcOn_selected p q after 0 0 1 (atomB z) (normalFrame z),
    show arcOn p q ver (axisA z) = _ from (normalized_atoms hz).1 ▸
    arcOn_selected p q after 0 1 2 (atomA z) (normalFrame z)]
  by_cases he : cut < visit (.inl 3) <;> by_cases hx : cut < visit (.inl 4) <;>
    by_cases ht : cut < visit (.inl 2) <;>
    simp only [af,E,X,T,he,hx,ht,decide_true,decide_false,Bool.true_eq_false,Bool.false_eq_true,
      if_true,if_false,Complex.ofReal_zero,zero_add,sub_zero,neg_mul,add_mul,sub_mul,zero_mul,
      hA,hB,hmass] <;>
    try simp only [Complex.real_smul]
  all_goals abel

end Bellman.SO2.S28
