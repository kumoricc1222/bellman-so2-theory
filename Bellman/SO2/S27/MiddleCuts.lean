import Bellman.SO2.S27.MixedAlgebra
import Bellman.SO2.S27.MiddleMesh
import Bellman.SO2.S27.ContinuousBarriers
import Bellman.SO2.S28.MeshLower

namespace Bellman.SO2.S27
open Set
open S28 (atomA atomB splitMass selectMass)

private theorem middle_atom_tail {z l q τ : ℝ} (hz : z ∈ Ioo 0 1) (visit : Fin 25 → ℕ) (j : ℕ)
    (hF : visit 24 ≤ j) (hr : visit 15 ≤ j) (hs : visit 20 ≤ j) (hH : visit 21 ≤ j) (hU : visit 17 ≤ j)
    (hM : j < visit 12) (hp : j < visit 3) (hq : j < visit 8) (ht : j < visit 0)
    (hJ : j < visit 9) (hW : j < visit 5) :
    let ν := cornerMass z l
    let c := splitMass q
    let L := baseMass z l q
    ∑ i : AtomicSource, (if j < visit (sourceLabel i) then
      sourceForce z l q 1 (meshAtomWeights (L-c+legA z*ν+τ) (c-legA z*ν-τ) ν) c i else 0) =
      L • atomA z - (2*c : ℝ) + ν • cis (S28.theta z) - (tangent l-tangent (entryAngle z l)) + (τ : ℂ) := by
  have hz' : z ∈ Icc 0 1 := ⟨hz.1.le,hz.2.le⟩
  have hiA : atomA z + atomB z = 1 := S28.atomA_add_atomB z
  have hc : atomB z*cis (-S28.theta z) = -(⟨0,legB z⟩ : ℂ) := by
    rw [corner_B hz]; apply Complex.ext <;> simp
  have hposrot : (legA z : ℂ) + (⟨0,legB z⟩ : ℂ) = cis (S28.theta z) := by
    apply Complex.ext <;> simp [cis_re,cis_im,S28.theta_cos hz,S28.theta_sin hz]
  have hθ : Real.arcsin (legB z) = S28.theta z := rfl
  rw [show tangent l-tangent (entryAngle z l) = cornerMass z l • cis (-S28.theta z) from
    corner_force_eq_chord z l]
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Fin.succ_zero_eq_one,sourceForce,sourceLabel,labelOf,forestVector_eq hz',forestNormal,forestAngle,
    meshAtomWeights,cis_pi,hθ,show Real.pi-S28.theta z = -S28.theta z+Real.pi by ring,cis_add_pi,
    not_lt.mpr hF,not_lt.mpr hr,not_lt.mpr hs,not_lt.mpr hH,not_lt.mpr hU,hM,hp,hq,ht,hJ,hW,
    Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
  linear_combination
    -(↑(baseMass z l q) - ↑(splitMass q) + ↑(legA z)*↑(cornerMass z l) + ↑τ) * hiA +
    ↑(cornerMass z l) * (hposrot - hc)

private theorem middle_arc_tail {z p q : ℝ} (hz : z ∈ Ioo 0 1) {k : ℕ}
    (visit : ArcSource k → ℕ) (j : ℕ)
    (h00 : ∀ i, visit (0,i,0) ≤ j) (h11 : ∀ i, visit (1,i,1) ≤ j)
    (h10 : ∀ i, j < visit (1,i,0)) (h01 : ∀ i, j < visit (0,i,1))
    (h12 : ∀ i, j < visit (1,i,2)) :
    ∑ a : ArcSource k, (if j < visit a then
      meshWeight p q k • forestVector z (meshNormal p q 1 a.1 a.2.1) a.2.2 else 0) =
    -2*atomB z*(tangent p-tangent q) - ∑ i : Fin (k+1),
      (legA z * selectMass p q (fun i => decide (j < visit (0,i,2))) i) •
        cis (meshMidpoint p q k i.val+S28.theta z) := by
  have hz' : z ∈ Icc 0 1 := ⟨hz.1.le,hz.2.le⟩
  have hA : atomA z = legA z • cis (S28.theta z) := by
    apply Complex.ext <;> simp [atomA,S28.theta_cos hz,S28.theta_sin hz,cis_re,cis_im,← legA_sq hz.2.le,pow_two]
  let t (i : Fin (k+1)) := meshMidpoint p q k i.val
  let w := meshWeight p q k
  let P (i : Fin (k+1)) := (legA z * selectMass p q (fun i => decide (j < visit (0,i,2))) i) • cis (t i+S28.theta z)
  have hh (i : Fin (k+1)) :
      (∑ a : Fin 3, (if j < visit (0,i,a) then
        w • forestVector z (meshNormal p q 1 0 i) a else 0)) +
      (∑ a : Fin 3, (if j < visit (1,i,a) then
        w • forestVector z (meshNormal p q 1 1 i) a else 0)) =
      -2*atomB z*(w • cis (t i))-P i := by
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    have hb := S28.atomA_add_atomB z
    simp only [forestVector_eq hz',meshNormal,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons,one_mul,mul_one,neg_mul,mul_neg,not_lt.mpr (h00 i),not_lt.mpr (h11 i),
      h10 i,h01 i,h12 i,if_true,if_false,zero_add,add_zero,zero_ne_one,one_ne_zero,reduceCtorEq]
    by_cases hp : j < visit (0,i,2)
    · simp only [hp,if_true,P,selectMass,decide_true,Complex.real_smul,Complex.ofReal_mul,cis_add]
      have hf : (legA z : ℂ)*cis (S28.theta z) = atomA z := by rw [hA,Complex.real_smul]
      linear_combination (↑w*cis (t i))*hb + (↑w*cis (t i)) * hf
    · simp only [hp,if_false,P,selectMass,decide_false,Bool.false_eq_true,mul_zero,zero_smul,Complex.real_smul,Complex.ofReal_zero,zero_mul]
      linear_combination (↑w*cis (t i))*hb
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (k+1))) = _) (fun i _ => hh i)
  rw [hsum,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [show (∑ i, w • cis (t i)) = tangent p-tangent q from sum_meshChords p q k]


/-- For the actual mixed source loads, cuts between F and M have norm at
most one whenever the contacts obey the geometric visit barriers. -/
theorem middle_mixed_cut_le (z : Icc (1/4 : ℝ) S28.e27) {k : ℕ}
    (v : Fin 25 → ℕ) (arc : ArcSource k → ℕ) (j : ℕ) {n : ℂ} (hn : ‖n‖ = 1)
    (hF : v 24 ≤ j) (hM : j < v 12) (hT : v 12 ≤ v 0)
    (hcore : v 15 ≤ v 24 ∧ v 20 ≤ v 24 ∧ v 12 ≤ v 3 ∧ v 12 ≤ v 8)
    (hcorner : v 21 ≤ v 24 ∧ v 17 ≤ v 24 ∧ v 12 ≤ v 9 ∧ v 12 ≤ v 5)
    (harc : ∀ σ i a, (S28.meshSlot σ a).barrier (v 24) (v 12) (arc (σ,i,a))) :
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
  have ha := middle_atom_tail hz v j hF (hcore.1.trans hF) (hcore.2.1.trans hF)
    (hcorner.1.trans hF) (hcorner.2.1.trans hF) hM (hM.trans_le hcore.2.2.1)
    (hM.trans_le hcore.2.2.2) (hM.trans_le hT) (hM.trans_le hcorner.2.2.1) (hM.trans_le hcorner.2.2.2)
    (l := l) (q := q) (τ := τ)
  dsimp only at ha
  rw [ha]
  have h00 (i : Fin (k+1)) : arc (0,i,0) ≤ j := (harc 0 i 0).trans hF
  have h11 (i : Fin (k+1)) : arc (1,i,1) ≤ j := (harc 1 i 1).trans hF
  have h10 (i : Fin (k+1)) : j < arc (1,i,0) := hM.trans_le (harc 1 i 0)
  have h01 (i : Fin (k+1)) : j < arc (0,i,1) := hM.trans_le (harc 0 i 1)
  have h12 (i : Fin (k+1)) : j < arc (1,i,2) := hM.trans_le (harc 1 i 2)
  rw [middle_arc_tail hz arc j h00 h11 h10 h01 h12]
  have hLate (i : Fin (k+1)) (h : decide (j < arc (0,i,2)) = true) :
      decide (v 24 < arc (0,i,2)) = true := decide_eq_true (hF.trans_lt (of_decide_eq_true h))
  have hc := middle_mesh_norm_le z (fun i => decide (j < arc (0,i,2)))
    (fun i => decide (v 24 < arc (0,i,2))) hLate
  dsimp only at hc
  convert hc using 1
  congr 1
  change _ = baseMass z l q • atomA z - (2*c : ℝ) + ν • cis (S28.theta z) -
    (tangent l-tangent p) - 2*atomB z*(tangent p-tangent q) + (τ : ℂ) - _
  dsimp only [l,p,q,c,ν,τ]
  simp only [neg_mul]
  abel

end Bellman.SO2.S27
