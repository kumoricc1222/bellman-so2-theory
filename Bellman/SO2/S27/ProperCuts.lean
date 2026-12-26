import Bellman.SO2.S27.ProperAlgebra
import Bellman.SO2.S27.MeshWindows
import Bellman.SO2.S27.OuterProjections

namespace Bellman.SO2.S27
open Set
open S28 (atomA atomB splitMass axisA axisB normalFrame initialMask terminalMask)

private theorem transfer_mass_le {z p q : ℝ} {k : ℕ}
    (hpq : p ≤ q) (hwidth : q-p ≤ Real.pi/2)
    (v : Fin 25 → ℕ) (arc : ArcSource k → ℕ) (j : ℕ) (initial : Bool)
    (hcut : initial = true → j < v 24) :
    let τ := transferMass z p q (v 24) arc
    let sE := properSelection arc j initial (if initial then 0 else 1) 2
    0 ≤ τ ∧
      τ + (if initial then legA z*(∑ _ ∈ sE,meshWeight p q k) else 0) ≤ legA z*(q-p) := by
  intro τ sE
  let w := meshWeight p q k
  let late := Finset.univ.filter (fun i : Fin (k+1) => v 24 < arc (0,i,2))
  have hτ : τ = legA z*(∑ _ ∈ late,w) := by
    simp only [τ,transferMass,late,w,Finset.sum_filter,S28.selectMass,decide_eq_true_eq]
  have hW : 0 ≤ w := meshWeight_nonneg hpq hwidth k
  have ha : 0 ≤ legA z := Real.sqrt_nonneg _
  have hsum (s : Finset (Fin (k+1))) : (∑ _ ∈ s,w) ≤ q-p :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hW)).trans
      (by simpa only [w,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one] using meshWeight_total_le hpq k)
  refine ⟨hτ ▸ mul_nonneg ha (Finset.sum_nonneg fun _ _ => hW),?_⟩
  cases initial
  · simpa only [hτ,Bool.false_eq_true,if_false,add_zero] using mul_le_mul_of_nonneg_left (hsum late) ha
  · have hdis : Disjoint late sE := Finset.disjoint_left.mpr fun i hi hj => by
      have hl : v 24 < arc (0,i,2) := (Finset.mem_filter.mp hi).2
      have he : arc (0,i,2) ≤ j := (Finset.mem_filter.mp hj).2
      exact (not_lt.mpr (he.trans (hcut rfl).le)) hl
    change τ + legA z*(∑ _ ∈ sE,w) ≤ legA z*(q-p)
    rw [hτ,← mul_add,← Finset.sum_union hdis]
    exact mul_le_mul_of_nonneg_left (hsum (late ∪ sE)) ha

private theorem mixed_norm_in_frame {z l p q L d ν c τ : ℝ} {k : ℕ}
    (hz : z ∈ Icc 0 1) (n : ℂ) (hn : ‖n‖ = 1)
    (v : Fin 25 → ℕ) (arc : ArcSource k → ℕ) (j : ℕ) (initial : Bool) :
    let load := mixedLoad z l p q n (L-d+τ) (d-τ) ν c k
    let atom := ∑ a : AtomicSource, (if (if initial then v (sourceLabel a) ≤ j else j < v (sourceLabel a)) then
      sourceForce z l q 1 (meshAtomWeights (L-d+τ) (d-τ) ν) c a else 0)
    let chord := ∑ a : ArcSource k, (if (if initial then arc a ≤ j else j < arc a) then
      meshWeight p q k • forestVector z (meshNormal p q 1 a.1 a.2.1) a.2.2 else 0)
    ‖∑ i ∈ Finset.univ.filter (fun i => meshVisit v arc i ≤ j), load i‖ =
      ‖((if initial then -atom else atom)*normalFrame z) +
        ((if initial then -chord else chord)*normalFrame z)‖ := by
  intro load atom chord
  have hsum :
      (∑ i : MeshSource k, (if (if initial then meshVisit v arc i ≤ j else j < meshVisit v arc i) then load i else 0)) =
        (atom+chord)*n := by
    rw [Finset.sum_congr rfl (g := fun i : MeshSource k =>
        (if (if initial then meshVisit v arc i ≤ j else j < meshVisit v arc i) then
          mixedLoad z l p q 1 (L-d+τ) (d-τ) ν c k i else 0)*n) ?_]
    · rw [← Finset.sum_mul,Fintype.sum_sum_type]
      rfl
    · intro i _
      by_cases hi : (if initial then meshVisit v arc i ≤ j else j < meshVisit v arc i)
      · simp only [hi,if_true]
        exact mixedLoad_frame z l p q n _ _ ν c k i
      · simp only [hi,if_false,zero_mul]
  cases initial
  · have hb := mixedLoad_balance hz l p q n (L-d+τ) (d-τ) ν c k
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i => meshVisit v arc i ≤ j)] at hb
    rw [eq_neg_of_add_eq_zero_left hb,norm_neg]
    simp only [not_le,Finset.sum_filter]
    simp only [Bool.false_eq_true,if_false] at hsum ⊢
    rw [hsum,← add_mul,norm_mul,norm_mul,hn,norm_frame hz]
  · rw [Finset.sum_filter]
    simp only [if_true] at hsum ⊢
    rw [hsum,← add_mul,← neg_add,norm_mul,norm_mul,norm_neg,hn,norm_frame hz]

/-- Both proper outer windows use the same certified affine force bound.
The terminal box may allow a late corner hypotenuse or require an early one. -/
theorem boxed_proper_cut_mode (z : Icc (1/4 : ℝ) S28.e27) {r : UniformArcBins} {boxes : ProperForceBoxes}
    (hcount : 0 < r.count) (hleft : (1/4:ℝ) < z)
    (hp : (r.lo:ℝ) ≤ entryAngle z (branchAngles z).1) (hq : (branchAngles z).2 ≤ (r.hi:ℝ))
    (hboxes : boxes.Fits z (splitMass (branchAngles z).2-legA z*cornerMass z (branchAngles z).1)
      (baseMass z (branchAngles z).1 (branchAngles z).2) (cornerMass z (branchAngles z).1))
    (hmid : midpointsGood r = true)
    (allowLateCorner zeroOnly : Bool) (hi : boxes.checkSide r true true = true)
    (ht : boxes.checkSideMode r false allowLateCorner zeroOnly = true)
    {k : ℕ} (v : Fin 25 → ℕ) (arc : ArcSource k → ℕ) {n : ℂ} (hn : ‖n‖ = 1)
    (h : MeshCoreWindows v arc) (j : ℕ)
    (hj : (j < v 24 ∧ (j < v 15 ∨ j < v 20)) ∨ (v 12 ≤ j ∧ (v 0 ≤ j ∨ v 3 ≤ j ∨ v 8 ≤ j)))
    (hLate : allowLateCorner = false → (v 0 ≤ j ∨ v 3 ≤ j ∨ v 8 ≤ j) → v 9 ≤ j)
    (hZero : zeroOnly = true → transferMass z (entryAngle z (branchAngles z).1) (branchAngles z).2 (v 24) arc = 0)
    (hFine : (r.count:ℝ)*(((branchAngles z).2-entryAngle z (branchAngles z).1)/((k:ℝ)+1)) ≤ 1/90000) :
    let l := (branchAngles z).1
    let p := entryAngle z l
    let q := (branchAngles z).2
    let ν := cornerMass z l
    let c := splitMass q
    let L := baseMass z l q
    let τ := transferMass z p q (v 24) arc
    ‖∑ i ∈ Finset.univ.filter (fun i => meshVisit v arc i ≤ j),
      mixedLoad z l p q n (L-c+legA z*ν+τ) (c-legA z*ν-τ) ν c k i‖ ≤ 1 := by
  intro l p q ν c L τ
  let d := c-legA z*ν
  have hz : (z:ℝ) ∈ Ioo 0 1 :=
    ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  have hz' : (z:ℝ) ∈ Icc 0 1 := ⟨hz.1.le,hz.2.le⟩
  have hpq : p < q := strict_branch_arc z hleft
  obtain ⟨hang,_⟩ := outerAngles_branch z
  have hwidth : q-p ≤ Real.pi/2 := by
    change OuterAngles l p q (S28.theta z) at hang
    linarith only [hang.total_width,hang.theta,hang.entry]
  have hload : L-c+legA z*ν+τ = L-d+τ := by dsimp only [d]; ring
  rw [hload]
  rcases hj with ⟨hF,hProper⟩ | ⟨hM,hProper⟩
  · rw [mixed_norm_in_frame hz' n hn v arc j true (d := d)]
    have hM := hF.trans h.first_lt_middle
    have hatom := initial_atomic_proper hz v j hF hM (hM.trans h.middle_lt_last)
      (hM.trans_le h.old.2.2.1) (hM.trans_le h.old.2.2.2)
      (hM.trans_le h.corner.2.2.1) (hM.trans_le h.corner.2.2.2) (τ := τ) (l := l) (q := q)
    have harc := proper_arc_force hz' arc j true
      (fun i => not_le.mpr (hM.trans_le (h.slots 1 i 0)))
      (fun i => not_le.mpr (hM.trans_le (h.slots 0 i 1)))
      (fun i => not_le.mpr (hM.trans_le (h.slots 1 i 2))) (p := p) (q := q)
    dsimp only at hatom harc ⊢
    simp only [if_true] at harc ⊢
    rw [hatom,harc]
    let mask := initialMask (decide (v 15 ≤ j)) (decide (v 20 ≤ j))
    let X := decide (v 17 ≤ j)
    let H := decide (v 21 ≤ j)
    have hmask : mask < 3 := S28.initial_mask_lt _ _ (hProper.imp
      (fun h => decide_eq_false (not_le.mpr h)) (fun h => decide_eq_false (not_le.mpr h)))
    have hExtra : (X,H) ∈ cornerStates true := by cases X <;> cases H <;> decide
    obtain ⟨hτ,hτm⟩ := transfer_mass_le (z := z) hpq.le hwidth v arc j true (fun _ => hF)
    have hb := ProperForceBoxes.meshForce_le r boxes hcount hz' hboxes hmid hpq hwidth hp hq
      true true X H false hExtra hi mask hmask τ hτ (fun h => by cases h) (properSelection arc j true 0 0)
      (properSelection arc j true 1 1) (properSelection arc j true 0 2) hτm hFine
    convert hb using 2
    unfold properMeshForce
    abel
  · rw [mixed_norm_in_frame hz' n hn v arc j false (d := d)]
    have hF := h.first_lt_middle.le.trans hM
    have hatom := terminal_atomic_proper hz v j hF hM (h.old.1.trans hF) (h.old.2.1.trans hF)
      (h.corner.1.trans hF) (h.corner.2.1.trans hF) (τ := τ) (l := l) (q := q)
    have harc := proper_arc_force hz' arc j false
      (fun i => not_lt.mpr ((h.slots 0 i 0).trans hF))
      (fun i => not_lt.mpr ((h.slots 1 i 1).trans hF))
      (fun i => not_lt.mpr ((h.slots 0 i 2).trans hM)) (p := p) (q := q)
    dsimp only at hatom harc ⊢
    simp only [Bool.false_eq_true,if_false] at harc ⊢
    rw [hatom,harc]
    let mask := terminalMask (decide (j < v 8)) (decide (j < v 3)) (decide (j < v 0))
    let X := decide (j < v 5)
    let H := decide (j < v 9)
    have hmask : mask < 7 := S28.terminal_mask_lt _ _ _ (by
      rcases hProper with a | b | c
      · exact Or.inr (Or.inr (decide_eq_false (not_lt.mpr a)))
      · exact Or.inr (Or.inl (decide_eq_false (not_lt.mpr b)))
      · exact Or.inl (decide_eq_false (not_lt.mpr c)))
    have hExtra : (X,H) ∈ cornerStates allowLateCorner := by
      cases hBool : allowLateCorner
      · have hH : H = false := decide_eq_false (not_lt.mpr (hLate hBool hProper))
        rw [hH]
        cases X <;> decide
      · cases X <;> cases H <;> decide
    obtain ⟨hτ,hτm⟩ := transfer_mass_le (z := z) hpq.le hwidth v arc j false (fun h => by cases h)
    have hb := ProperForceBoxes.meshForce_le r boxes hcount hz' hboxes hmid hpq hwidth hp hq
      false allowLateCorner X H zeroOnly hExtra ht mask hmask τ hτ hZero (properSelection arc j false 1 0)
      (properSelection arc j false 0 1) (properSelection arc j false 1 2) hτm hFine
    convert hb using 2
    unfold properMeshForce
    abel

theorem boxed_proper_cut_le (z : Icc (1/4 : ℝ) S28.e27) {r : UniformArcBins} {boxes : ProperForceBoxes}
    (hcount : 0 < r.count) (hleft : (1/4:ℝ) < z)
    (hp : (r.lo:ℝ) ≤ entryAngle z (branchAngles z).1) (hq : (branchAngles z).2 ≤ (r.hi:ℝ))
    (hboxes : boxes.Fits z (splitMass (branchAngles z).2-legA z*cornerMass z (branchAngles z).1)
      (baseMass z (branchAngles z).1 (branchAngles z).2) (cornerMass z (branchAngles z).1))
    (hmid : midpointsGood r = true)
    (allowLateCorner : Bool) (hi : boxes.checkSide r true true = true)
    (ht : boxes.checkSide r false allowLateCorner = true)
    {k : ℕ} (v : Fin 25 → ℕ) (arc : ArcSource k → ℕ) {n : ℂ} (hn : ‖n‖ = 1)
    (h : MeshCoreWindows v arc) (j : ℕ)
    (hj : (j < v 24 ∧ (j < v 15 ∨ j < v 20)) ∨ (v 12 ≤ j ∧ (v 0 ≤ j ∨ v 3 ≤ j ∨ v 8 ≤ j)))
    (hLate : allowLateCorner = false → (v 0 ≤ j ∨ v 3 ≤ j ∨ v 8 ≤ j) → v 9 ≤ j)
    (hFine : (r.count:ℝ)*(((branchAngles z).2-entryAngle z (branchAngles z).1)/((k:ℝ)+1)) ≤ 1/90000) :
    let l := (branchAngles z).1
    let p := entryAngle z l
    let q := (branchAngles z).2
    let ν := cornerMass z l
    let c := splitMass q
    let L := baseMass z l q
    let τ := transferMass z p q (v 24) arc
    ‖∑ i ∈ Finset.univ.filter (fun i => meshVisit v arc i ≤ j),
      mixedLoad z l p q n (L-c+legA z*ν+τ) (c-legA z*ν-τ) ν c k i‖ ≤ 1 :=
  boxed_proper_cut_mode z hcount hleft hp hq hboxes hmid allowLateCorner false hi ht v arc hn h j hj hLate
    (fun h => by cases h) hFine

end Bellman.SO2.S27
