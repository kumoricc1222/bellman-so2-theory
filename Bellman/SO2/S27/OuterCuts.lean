import Bellman.SO2.S27.OuterReduction
import Bellman.SO2.S27.OuterMesh

namespace Bellman.SO2.S27
open Set
open S28 (atomA atomB splitMass selectMass chosen)

private theorem arc_leg_A {z : ℝ} (hz : z ∈ Ioo 0 1) (u : ℝ) :
    cis u * atomA z = legA z • cis (u+S28.theta z) := by
  have hA : atomA z = legA z • cis (S28.theta z) := by
    apply Complex.ext <;>
      simp [atomA,S28.theta_cos hz,S28.theta_sin hz,cis_re,cis_im,← legA_sq hz.2.le,pow_two]
  rw [hA,cis_add,mul_smul_comm]

private theorem arc_leg_B {z : ℝ} (hz : z ∈ Ioo 0 1) (u : ℝ) :
    cis u * atomB z = legB z • cis (u+S28.theta z-Real.pi/2) := by
  have hθ : atomB z = legB z • cis (S28.theta z-Real.pi/2) := by
    apply Complex.ext
    · simp only [atomB,cis_re,Complex.smul_re,smul_eq_mul,Real.cos_sub_pi_div_two,S28.theta_sin hz]
      rw [← pow_two,legB_sq hz.1.le]
    · simp only [atomB,cis_im,Complex.smul_im,smul_eq_mul,Real.sin_sub_pi_div_two,S28.theta_cos hz]
      ring
  rw [hθ,show u+S28.theta z-Real.pi/2 = u+(S28.theta z-Real.pi/2) by ring,cis_add,mul_smul_comm]

private theorem terminal_atom_cut {z l q τ : ℝ} (hz : z ∈ Ioo 0 1) (v : Fin 25 → ℕ) (j : ℕ)
    (hF : v 24 ≤ j) (hM : v 12 ≤ j) (hr : v 15 ≤ j) (hs : v 20 ≤ j)
    (hH : v 21 ≤ j) (hU : v 17 ≤ j) (hp : j < v 3) (hq : j < v 8) (hT : j < v 0) :
    let ν := cornerMass z l
    let c := splitMass q
    let L := baseMass z l q
    let θ := S28.theta z
    let D := tangent l-tangent (entryAngle z l)
    ∑ i : AtomicSource, (if j < v (sourceLabel i) then
      sourceForce z l q 1 (meshAtomWeights (L-c+legA z*ν+τ) (c-legA z*ν-τ) ν) c i else 0) =
      L • atomA z - (c : ℂ) + ν • cis θ - D +
      (if j < v 9 then 0 else D) + (if j < v 5 then 0 else (legB z*ν) • cis (-(Real.pi/2))) := by
  have hz' : z ∈ Icc 0 1 := ⟨hz.1.le,hz.2.le⟩
  have hiA : atomA z + atomB z = 1 := S28.atomA_add_atomB z
  have hcb : atomB z * cis (-S28.theta z) = legB z • cis (-(Real.pi/2)) := by
    rw [mul_comm,arc_leg_B hz,neg_add_cancel,zero_sub]
  have hca : atomA z * cis (-S28.theta z) = (legA z : ℂ) := by
    rw [mul_comm,arc_leg_A hz,neg_add_cancel,cis_zero,Complex.real_smul,mul_one]
  have hposrot : (legA z : ℂ) - atomB z*cis (-S28.theta z) = cis (S28.theta z) := by
    rw [corner_B hz]
    apply Complex.ext <;> simp [cis_re,cis_im,S28.theta_cos hz,S28.theta_sin hz]
  have hθ : Real.arcsin (legB z) = S28.theta z := rfl
  rw [show tangent l-tangent (entryAngle z l) = cornerMass z l • cis (-S28.theta z) from
    corner_force_eq_chord z l]
  by_cases hJ : j < v 9 <;> by_cases hW : j < v 5 <;>
    simp [Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero,
      Fin.succ_zero_eq_one,sourceForce,sourceLabel,labelOf,forestVector_eq hz',forestNormal,forestAngle,
      meshAtomWeights,cis_pi,hθ,show Real.pi-S28.theta z = -S28.theta z+Real.pi by ring,cis_add_pi,
      not_lt.mpr hF,not_lt.mpr hM,not_lt.mpr hr,not_lt.mpr hs,not_lt.mpr hH,not_lt.mpr hU,hp,hq,hT,hJ,hW,
      Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul] <;>
    simp only [hW,if_true,if_false,zero_mul,hca,Complex.real_smul] at * <;>
    first
    | linear_combination
        -(↑(baseMass z l q) - ↑(splitMass q) + ↑(legA z)*↑(cornerMass z l) + ↑τ) * hiA +
        ↑(cornerMass z l) * hposrot
    | linear_combination
        -(↑(baseMass z l q) - ↑(splitMass q) + ↑(legA z)*↑(cornerMass z l) + ↑τ) * hiA +
        ↑(cornerMass z l) * (hposrot + hcb)

private theorem terminal_arc_cut {z p q : ℝ} (hz : z ∈ Ioo 0 1) {k : ℕ}
    (arc : ArcSource k → ℕ) (j : ℕ)
    (h00 : ∀ i, arc (0,i,0) ≤ j) (h11 : ∀ i, arc (1,i,1) ≤ j)
    (h02 : ∀ i, arc (0,i,2) ≤ j) :
    let t (i : Fin (k+1)) := meshMidpoint p q k i.val
    let hyp (i : Fin (k+1)) := decide (arc (1,i,0) ≤ j)
    let x (i : Fin (k+1)) := decide (arc (0,i,1) ≤ j)
    let y (i : Fin (k+1)) := decide (arc (1,i,2) ≤ j)
    ∑ a : ArcSource k, (if j < arc a then
      meshWeight p q k • forestVector z (meshNormal p q 1 a.1 a.2.1) a.2.2 else 0) =
      -2*atomB z*(tangent p-tangent q) + (∑ i, selectMass p q hyp i • cis (t i)) +
      ∑ i, ((legB z*selectMass p q x i) • cis (t i+S28.theta z-Real.pi/2) +
        (legA z*selectMass p q y i) • (-cis (t i+S28.theta z))) := by
  intro t hyp x y
  let w := meshWeight p q k
  have hz' : z ∈ Icc 0 1 := ⟨hz.1.le,hz.2.le⟩
  have hh (i : Fin (k+1)) :
      (∑ a : Fin 3, (if j < arc (0,i,a) then
        w • forestVector z (meshNormal p q 1 0 i) a else 0)) +
      (∑ a : Fin 3, (if j < arc (1,i,a) then
        w • forestVector z (meshNormal p q 1 1 i) a else 0)) =
      (-2*atomB z)*(w • cis (t i)) + selectMass p q hyp i • cis (t i) +
      ((legB z*selectMass p q x i) • cis (t i+S28.theta z-Real.pi/2) +
        (legA z*selectMass p q y i) • (-cis (t i+S28.theta z))) := by
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    have hb := S28.atomA_add_atomB z
    have hA := arc_leg_A hz (t i)
    have hB := arc_leg_B hz (t i)
    simp only [forestVector_eq hz',meshNormal,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons,one_mul,mul_one,
      neg_mul,mul_neg,not_lt.mpr (h00 i),not_lt.mpr (h11 i),not_lt.mpr (h02 i),
      if_true,if_false,zero_add,add_zero,zero_ne_one,one_ne_zero,reduceCtorEq,neg_neg]
    change (if j < arc (0,i,1) then w • -(atomB z*cis (t i)) else 0) +
      ((if j < arc (1,i,0) then w • -cis (t i) else 0) +
        (if j < arc (1,i,2) then w • (atomA z*cis (t i)) else 0)) = _
    rw [show (legB z*selectMass p q x i) • cis (t i+S28.theta z-Real.pi/2) =
      selectMass p q x i • (cis (t i)*atomB z) by
        rw [mul_comm (legB z),mul_smul,← hB]]
    rw [show (legA z*selectMass p q y i) • (-cis (t i+S28.theta z)) =
      -(selectMass p q y i • (cis (t i)*atomA z)) by
        rw [smul_neg,mul_comm (legA z),mul_smul,← hA]]
    simp only [← not_le]
    by_cases h1 : arc (1,i,0) ≤ j <;> by_cases h2 : arc (0,i,1) ≤ j <;> by_cases h3 : arc (1,i,2) ≤ j <;>
      simp [hyp,x,y,selectMass,h1,h2,h3,Complex.real_smul] <;>
      linear_combination (↑w*cis (t i))*hb
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun i _ => hh i)]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  rw [show (∑ i, w • cis (t i)) = tangent p-tangent q from sum_meshChords p q k]

/-- The clean terminal cuts after M allow either state of each corner load.
All three old terminal labels are still ahead of the cut. -/
theorem terminal_clean_mixed_cut_le (z : Icc (1/4 : ℝ) S28.e27) {k : ℕ}
    (v : Fin 25 → ℕ) (arc : ArcSource k → ℕ) (j : ℕ) {n : ℂ} (hn : ‖n‖ = 1)
    (h : MeshCoreWindows v arc) (hM : v 12 ≤ j) (hT : j < v 0) (hp : j < v 3) (hq : j < v 8) :
    let l := (branchAngles z).1
    let p := entryAngle z l
    let q := (branchAngles z).2
    let ν := cornerMass z l
    let c := splitMass q
    let L := baseMass z l q
    let τ := transferMass z p q (v 24) arc
    ‖∑ i ∈ Finset.univ.filter (fun i => meshVisit v arc i ≤ j),
      mixedLoad z l p q n (L-c+legA z*ν+τ) (c-legA z*ν-τ) ν c k i‖ ≤ 1 := by
  classical
  intro l p q ν c L τ
  have hz : (z:ℝ) ∈ Ioo 0 1 :=
    ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  have hb := mixedLoad_balance ⟨hz.1.le,hz.2.le⟩ l p q n (L-c+legA z*ν+τ) (c-legA z*ν-τ) ν c k
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i => meshVisit v arc i ≤ j)] at hb
  rw [eq_neg_of_add_eq_zero_left hb,norm_neg]
  simp only [not_le,Finset.sum_filter]
  let load := mixedLoad z l p q 1 (L-c+legA z*ν+τ) (c-legA z*ν-τ) ν c k
  have hframe : (∑ i : MeshSource k, if j < meshVisit v arc i then
      mixedLoad z l p q n (L-c+legA z*ν+τ) (c-legA z*ν-τ) ν c k i else 0) =
      (∑ i : MeshSource k, if j < meshVisit v arc i then load i else 0)*n := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split
    · exact mixedLoad_frame z l p q n _ _ ν c k i
    · simp
  rw [hframe,norm_mul,hn,mul_one,Fintype.sum_sum_type]
  simp only [load,meshVisit,mixedLoad]
  have hF := h.first_lt_middle.le.trans hM
  have ha := terminal_atom_cut hz v j hF hM (h.old.1.trans hF) (h.old.2.1.trans hF)
    (h.corner.1.trans hF) (h.corner.2.1.trans hF) hp hq hT (l := l) (q := q) (τ := τ)
  dsimp only at ha
  rw [ha]
  have h00 (i : Fin (k+1)) : arc (0,i,0) ≤ j := (h.slots 0 i 0).trans hF
  have h11 (i : Fin (k+1)) : arc (1,i,1) ≤ j := (h.slots 1 i 1).trans hF
  have h02 (i : Fin (k+1)) : arc (0,i,2) ≤ j := (h.slots 0 i 2).trans hM
  rw [terminal_arc_cut hz arc j h00 h11 h02]
  have hbase := terminal_force_base hz (branch_solves_contacts z).1
  change L • atomA z - (c : ℂ) + ν • cis (S28.theta z) -
    (tangent l-tangent p) - 2*atomB z*(tangent p-tangent q) = tangent q at hbase
  have hmesh := clean_outer_mesh_norm_le z
    (fun i => decide (j < arc (1,i,0))) (fun i => decide (arc (0,i,1) ≤ j))
    (fun i => decide (arc (1,i,2) ≤ j)) (fun _ => false)
    (decide (j < v 9)) (decide (v 5 ≤ j)) (fun _ _ => rfl)
  dsimp only at hmesh
  convert hmesh using 2
  simp only [selectMass,decide_false,Bool.false_eq_true,if_false,mul_zero,zero_smul,
    Finset.sum_const_zero,add_zero,decide_eq_true_eq]
  have hd : tangent l-tangent p = ν • cis (-S28.theta z) := corner_force_eq_chord z l
  have hsel (i : Fin (k+1)) :
      (if j < arc (1,i,0) then meshWeight p q k else 0) • cis (meshMidpoint p q k i.val) +
      (if arc (1,i,0) ≤ j then meshWeight p q k else 0) • cis (meshMidpoint p q k i.val) =
      meshWeight p q k • cis (meshMidpoint p q k i.val) := by
    by_cases h : arc (1,i,0) ≤ j <;> simp [h,not_lt]
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (k+1))) = _) fun i _ => hsel i
  rw [Finset.sum_add_distrib,sum_meshChords] at hsum
  simp only [Complex.real_smul] at hbase hsum hd ⊢
  change tangent l-tangent (entryAngle z l) = (ν : ℂ)*cis (-S28.theta z) at hd
  dsimp only [L,c,l,p,q,ν] at hd hbase hsum ⊢
  by_cases hj : j < v 9
  · by_cases hw : v 5 ≤ j
    · simp only [hj,hw,not_lt.mpr hw,if_true,if_false,zero_mul,add_zero]
      linear_combination hbase + hsum - hd
    · simp only [hj,hw,lt_of_not_ge hw,if_true,if_false,Complex.ofReal_zero,zero_mul,add_zero]
      linear_combination hbase + hsum - hd
  · by_cases hw : v 5 ≤ j
    · simp only [hj,hw,not_lt.mpr hw,if_true,if_false,Complex.ofReal_zero,zero_mul,sub_zero]
      linear_combination hbase + hsum
    · simp only [hj,hw,lt_of_not_ge hw,if_true,if_false,Complex.ofReal_zero,zero_mul,sub_zero,add_zero]
      linear_combination hbase + hsum

private theorem initial_atom_cut {z l q τ : ℝ} (hz : z ∈ Ioo 0 1) (v : Fin 25 → ℕ) (j : ℕ)
    (hF : j < v 24) (hM : j < v 12) (hr : v 15 ≤ j) (hs : v 20 ≤ j)
    (hJ : j < v 9) (hW : j < v 5) (hp : j < v 3) (hq : j < v 8) (hT : j < v 0)
    (hc : S28.contactEquation z l q = 0) :
    let ν := cornerMass z l
    let c := splitMass q
    let L := baseMass z l q
    let θ := S28.theta z
    (-(∑ i : AtomicSource, (if v (sourceLabel i) ≤ j then
      sourceForce z l q 1 (meshAtomWeights (L-c+legA z*ν+τ) (c-legA z*ν-τ) ν) c i else 0))) =
      tangent l + (atomB z-atomA z)*(tangent (entryAngle z l)-tangent q) + (τ : ℂ) -
      (if v 21 ≤ j then ν else 0) • cis (-θ) +
      (if j < v 17 then legB z*ν else 0) • cis (-(Real.pi/2)) := by
  have hz' : z ∈ Icc 0 1 := ⟨hz.1.le,hz.2.le⟩
  have hiA : atomA z + atomB z = 1 := S28.atomA_add_atomB z
  have hcb : atomB z * cis (-S28.theta z) = legB z • cis (-(Real.pi/2)) := by
    rw [mul_comm,arc_leg_B hz,neg_add_cancel,zero_sub]
  have hca : atomA z * cis (-S28.theta z) = (legA z : ℂ) := by
    rw [mul_comm,arc_leg_A hz,neg_add_cancel,cis_zero,Complex.real_smul,mul_one]
  have hd : tangent l-tangent (entryAngle z l) = cornerMass z l • cis (-S28.theta z) :=
    corner_force_eq_chord z l
  have hposrot : (legA z : ℂ) - atomB z*cis (-S28.theta z) = cis (S28.theta z) := by
    rw [corner_B hz]
    apply Complex.ext <;> simp [cis_re,cis_im,S28.theta_cos hz,S28.theta_sin hz]
  have hbase : baseMass z l q • atomA z - (splitMass q : ℂ) =
      tangent l + (atomB z-atomA z)*(tangent l-tangent q) := by
    have ht := terminal_force_base hz hc
    dsimp only at ht
    simp only [Complex.real_smul] at ht hd ⊢
    linear_combination ht + (atomA z-atomB z)*hd +
      (tangent (entryAngle z l)-tangent q)*hiA + ↑(cornerMass z l)*(hposrot+hca)
  have hθ : Real.arcsin (legB z) = S28.theta z := rfl
  simp only [← not_le]
  by_cases hH : v 21 ≤ j <;> by_cases hU : v 17 ≤ j <;>
    simp [Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero,
      Fin.succ_zero_eq_one,sourceForce,sourceLabel,labelOf,forestVector_eq hz',forestNormal,forestAngle,
      meshAtomWeights,cis_pi,hθ,show Real.pi-S28.theta z = -S28.theta z+Real.pi by ring,cis_add_pi,
      not_le.mpr hF,not_le.mpr hM,hr,hs,not_le.mpr hJ,not_le.mpr hW,not_le.mpr hp,not_le.mpr hq,
      not_le.mpr hT,hH,hU,
      Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul] <;>
    simp only [Complex.real_smul] at hbase hcb hd
  all_goals
    first
    | linear_combination hbase - (atomA z-atomB z)*hd +
        (↑(legA z)*↑(cornerMass z l)+↑τ-↑(splitMass q))*hiA - ↑(cornerMass z l)*hca
    | linear_combination hbase - (atomA z-atomB z)*hd +
        (↑(legA z)*↑(cornerMass z l)+↑τ-↑(splitMass q))*hiA + ↑(cornerMass z l)*(hcb-hca)

private theorem initial_arc_cut {z p q : ℝ} (hz : z ∈ Ioo 0 1) {k : ℕ}
    (arc : ArcSource k → ℕ) (j : ℕ)
    (h01 : ∀ i, j < arc (0,i,1)) (h10 : ∀ i, j < arc (1,i,0))
    (h12 : ∀ i, j < arc (1,i,2)) :
    let t (i : Fin (k+1)) := meshMidpoint p q k i.val
    let hyp (i : Fin (k+1)) := decide (arc (0,i,0) ≤ j)
    let x (i : Fin (k+1)) := decide (arc (1,i,1) ≤ j)
    let y (i : Fin (k+1)) := decide (arc (0,i,2) ≤ j)
    ∑ a : ArcSource k, (if arc a ≤ j then
      meshWeight p q k • forestVector z (meshNormal p q 1 a.1 a.2.1) a.2.2 else 0) =
      (chosen (selectMass p q hyp) t 1 + chosen (selectMass p q x) t (atomB z)) -
        chosen (selectMass p q y) t (atomA z) := by
  intro t hyp x y
  let w := meshWeight p q k
  have hz' : z ∈ Icc 0 1 := ⟨hz.1.le,hz.2.le⟩
  have hh (i : Fin (k+1)) :
      (∑ a : Fin 3, (if arc (0,i,a) ≤ j then
        w • forestVector z (meshNormal p q 1 0 i) a else 0)) +
      (∑ a : Fin 3, (if arc (1,i,a) ≤ j then
        w • forestVector z (meshNormal p q 1 1 i) a else 0)) =
      selectMass p q hyp i • (cis (t i)*1) + selectMass p q x i • (cis (t i)*atomB z) -
        selectMass p q y i • (cis (t i)*atomA z) := by
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    simp only [forestVector_eq hz',meshNormal,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons,one_mul,mul_one,
      neg_mul,mul_neg,not_le.mpr (h01 i),not_le.mpr (h10 i),not_le.mpr (h12 i),
      if_true,if_false,zero_add,add_zero,zero_ne_one,one_ne_zero,reduceCtorEq,neg_neg]
    by_cases h1 : arc (0,i,0) ≤ j <;> by_cases h2 : arc (1,i,1) ≤ j <;> by_cases h3 : arc (0,i,2) ≤ j <;>
      simp [hyp,x,y,selectMass,h1,h2,h3,Complex.real_smul] <;> ring
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => hh i)]
  simp only [chosen,Finset.sum_add_distrib,Finset.sum_sub_distrib]

/-- The clean initial cuts precede F and follow both old initial labels.
The corner loads and all early cut selections are unrestricted. -/
theorem initial_clean_mixed_cut_le (z : Icc (1/4 : ℝ) S28.e27) {k : ℕ}
    (v : Fin 25 → ℕ) (arc : ArcSource k → ℕ) (j : ℕ) {n : ℂ} (hn : ‖n‖ = 1)
    (h : MeshCoreWindows v arc) (hF : j < v 24) (hr : v 15 ≤ j) (hs : v 20 ≤ j) :
    let l := (branchAngles z).1
    let p := entryAngle z l
    let q := (branchAngles z).2
    let ν := cornerMass z l
    let c := splitMass q
    let L := baseMass z l q
    let τ := transferMass z p q (v 24) arc
    ‖∑ i ∈ Finset.univ.filter (fun i => meshVisit v arc i ≤ j),
      mixedLoad z l p q n (L-c+legA z*ν+τ) (c-legA z*ν-τ) ν c k i‖ ≤ 1 := by
  classical
  intro l p q ν c L τ
  have hz : (z:ℝ) ∈ Ioo 0 1 :=
    ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  let load := mixedLoad z l p q 1 (L-c+legA z*ν+τ) (c-legA z*ν-τ) ν c k
  rw [Finset.sum_filter]
  have hframe : (∑ i : MeshSource k, if meshVisit v arc i ≤ j then
      mixedLoad z l p q n (L-c+legA z*ν+τ) (c-legA z*ν-τ) ν c k i else 0) =
      (∑ i : MeshSource k, if meshVisit v arc i ≤ j then load i else 0)*n := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    split
    · exact mixedLoad_frame z l p q n _ _ ν c k i
    · simp
  rw [hframe,norm_mul,hn,mul_one,← norm_neg,Fintype.sum_sum_type,neg_add]
  simp only [load,meshVisit,mixedLoad]
  have hM := hF.trans h.first_lt_middle
  have ha := initial_atom_cut hz v j hF hM hr hs (hM.trans_le h.corner.2.2.1)
    (hM.trans_le h.corner.2.2.2) (hM.trans_le h.old.2.2.1)
    (hM.trans_le h.old.2.2.2) (hM.trans h.middle_lt_last) (branch_solves_contacts z).1 (τ := τ)
  dsimp only at ha
  rw [ha]
  have h01 (i : Fin (k+1)) : j < arc (0,i,1) := hM.trans_le (h.slots 0 i 1)
  have h10 (i : Fin (k+1)) : j < arc (1,i,0) := hM.trans_le (h.slots 1 i 0)
  have h12 (i : Fin (k+1)) : j < arc (1,i,2) := hM.trans_le (h.slots 1 i 2)
  rw [initial_arc_cut hz arc j h01 h10 h12]
  let t (i : Fin (k+1)) := meshMidpoint p q k i.val
  let hyp (i : Fin (k+1)) := decide (arc (0,i,0) ≤ j)
  let x (i : Fin (k+1)) := decide (arc (1,i,1) ≤ j)
  let y (i : Fin (k+1)) := decide (arc (0,i,2) ≤ j)
  let late (i : Fin (k+1)) := decide (v 24 < arc (0,i,2))
  let between (i : Fin (k+1)) := decide (j < arc (0,i,2) ∧ arc (0,i,2) ≤ v 24)
  have hmesh := clean_outer_mesh_norm_le z hyp (fun i => !x i) between late
    (decide (v 21 ≤ j)) (decide (j < v 17)) (fun i hi =>
      decide_eq_false (not_lt_of_ge ((of_decide_eq_true hi).2)))
  dsimp only at hmesh
  convert hmesh using 2
  have hτ : (τ : ℂ) = ∑ i, (legA z*selectMass p q late i) • (1 : ℂ) := by
    simp [τ,transferMass,late,Finset.mul_sum,Complex.ofReal_sum,Complex.real_smul]
  have hX (i : Fin (k+1)) :
      selectMass p q x i + selectMass p q (fun j => !x j) i = meshWeight p q k := by
    cases hx : x i <;> simp [selectMass,hx]
  have hY (i : Fin (k+1)) : selectMass p q y i + selectMass p q late i + selectMass p q between i =
      meshWeight p q k := by
    by_cases hi : arc (0,i,2) ≤ j
    · have hf : arc (0,i,2) ≤ v 24 := hi.trans hF.le
      simp only [selectMass,y,late,between,← not_le]; simp [hi,hf]
    · by_cases hf : arc (0,i,2) ≤ v 24 <;>
        simp only [selectMass,y,late,between,← not_le] <;> simp [hi,hf]
  have hsumX := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (k+1))) = _) (fun i _ =>
    congrArg (fun r : ℝ => r • (cis (t i)*atomB z)) (hX i))
  have hsumY := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (k+1))) = _) (fun i _ =>
    congrArg (fun r : ℝ => r • (cis (t i)*atomA z)) (hY i))
  simp only [add_smul,Finset.sum_add_distrib] at hsumX hsumY
  change chosen (selectMass p q x) t (atomB z) + chosen (selectMass p q (fun i => !x i)) t (atomB z) =
    chosen (fun _ : Fin (k+1) => meshWeight p q k) t (atomB z) at hsumX
  change chosen (selectMass p q y) t (atomA z) + chosen (selectMass p q late) t (atomA z) +
    chosen (selectMass p q between) t (atomA z) =
      chosen (fun _ : Fin (k+1) => meshWeight p q k) t (atomA z) at hsumY
  rw [S28.chosen_dir_mul (fun _ : Fin (k+1) => meshWeight p q k) t,
      show (∑ i, meshWeight p q k • cis (t i)) = tangent p-tangent q from sum_meshChords p q k] at hsumX hsumY
  have hlegA (a : ℝ) (i : Fin (k+1)) : (legA z*a) • cis (t i+S28.theta z) =
      a • (cis (t i)*atomA z) := by
    rw [arc_leg_A hz,smul_smul,mul_comm a]
  have hlegB (a : ℝ) (i : Fin (k+1)) : (legB z*a) • cis (t i+S28.theta z-Real.pi/2) =
      a • (cis (t i)*atomB z) := by
    rw [arc_leg_B hz,smul_smul,mul_comm a]
  simp only [Finset.sum_add_distrib,smul_sub,Finset.sum_sub_distrib,smul_neg,Finset.sum_neg_distrib,
    decide_eq_true_eq]
  dsimp only [t,p,q,l] at hlegA hlegB
  simp_rw [hlegA,hlegB]
  rw [S28.chosen_dir_one]
  change tangent l + (atomB z-atomA z)*(tangent p-tangent q) + (τ : ℂ) -
      (if v 21 ≤ j then ν else 0) • cis (-S28.theta z) +
      (if j < v 17 then legB z*ν else 0) • cis (-(Real.pi/2)) +
      -((∑ i, selectMass p q hyp i • cis (t i)) + chosen (selectMass p q x) t (atomB z) -
        chosen (selectMass p q y) t (atomA z)) =
    tangent l - (∑ i, selectMass p q hyp i • cis (t i)) -
    (if v 21 ≤ j then ν else 0) • cis (-S28.theta z) +
    ((∑ i, (legA z*selectMass p q late i) • (1 : ℂ)) - chosen (selectMass p q late) t (atomA z)) +
    ((chosen (selectMass p q (fun i => !x i)) t (atomB z) -
      chosen (selectMass p q between) t (atomA z)) +
      (if j < v 17 then legB z*ν else 0) • cis (-(Real.pi/2)))
  rw [← hτ]
  linear_combination -hsumX + hsumY

/-- The remaining cuts in the ordered class are precisely the initial
proper subsets and the terminal proper subsets of the old loads. -/
def OrderedProperBound (z : Icc (1/4 : ℝ) S28.e27) : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (v : Fin 25 → ℕ) (arc : ArcSource k → ℕ),
    MeshWindows v arc → ∀ (n : ℂ), ‖n‖ = 1 → ∀ cut : ℕ,
    ((cut < v 24 ∧ (cut < v 15 ∨ cut < v 20)) ∨
      (v 12 ≤ cut ∧ (v 0 ≤ cut ∨ v 3 ≤ cut ∨ v 8 ≤ cut))) →
    let l := (branchAngles z).1
    let p := entryAngle z l
    let q := (branchAngles z).2
    let ν := cornerMass z l
    let c := splitMass q
    let L := baseMass z l q
    let τ := transferMass z p q (v 24) arc
    ‖∑ i ∈ Finset.univ.filter (fun i => meshVisit v arc i ≤ cut),
      mixedLoad z l p q n (L-c+legA z*ν+τ) (c-legA z*ν-τ) ν c k i‖ ≤ 1

/-- The low ordered class visits the corner hypotenuse before any old
terminal atom, also when the visit times coincide. -/
theorem corner_before_terminal_proper {k : ℕ} {v : Fin 25 → ℕ} {arc : ArcSource k → ℕ}
    (h : MeshWindows v arc) {cut : ℕ} (hc : v 0 ≤ cut ∨ v 3 ≤ cut ∨ v 8 ≤ cut) :
    v 9 ≤ cut := by
  rcases hc with ht | hp | hq
  · exact h.joint.1.trans ht
  · exact h.joint.2.1.trans hp
  · exact h.joint.2.2.trans hq

theorem orderedOuterBound_of_proper (z : Icc (1/4 : ℝ) S28.e27)
    (hproper : OrderedProperBound z) : OrderedOuterBound z := by
  obtain ⟨k₀,hk₀⟩ := hproper
  refine ⟨k₀,?_⟩
  intro k hk v arc h n hn cut hcut
  rcases hcut with hF | hM
  · by_cases hc : v 15 ≤ cut ∧ v 20 ≤ cut
    · exact initial_clean_mixed_cut_le z v arc cut hn h.toMeshCoreWindows hF hc.1 hc.2
    · exact hk₀ k hk v arc h n hn cut (Or.inl ⟨hF,by omega⟩)
  · by_cases hc : cut < v 0 ∧ cut < v 3 ∧ cut < v 8
    · exact terminal_clean_mixed_cut_le z v arc cut hn h.toMeshCoreWindows hM hc.1 hc.2.1 hc.2.2
    · exact hk₀ k hk v arc h n hn cut (Or.inr ⟨hM,by omega⟩)

/-- The low parameter range reduces exactly to the proper outer cuts of
the ordered certificate. The 30-degree endpoint is unconditional. -/
theorem low_closed_exact_of_proper (z : Icc (1/4 : ℝ) S28.e27)
    (hz : (z:ℝ) ≤ 51/200) (hproper : (1/4:ℝ) < z → OrderedProperBound z) :
    optimum z = length (candidate z) :=
  low_closed_exact_of_outer z hz (fun hl => orderedOuterBound_of_proper z (hproper hl))

end Bellman.SO2.S27
