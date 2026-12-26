import Bellman.SO2.S27.MixedAlgebra
import Bellman.SO2.S27.ProperMesh
import Bellman.SO2.S28.ProperCuts

namespace Bellman.SO2.S27
open Set
open S28 (atomA atomB splitMass axisA axisB normalFrame initialMask terminalMask sideBase sideSlope arcOn)

private theorem normalized_atoms {z : ℝ} (hz : z ∈ Icc 0 1) :
    atomA z*normalFrame z = axisA z ∧ atomB z*normalFrame z = axisB z := by
  have ha := legA_sq hz.2
  have hb := legB_sq hz.1
  constructor <;> apply Complex.ext <;>
    simp only [atomA,atomB,axisA,axisB,normalFrame,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,add_zero,zero_add]
  · linear_combination -legB z*ha
  · linear_combination legA z*hb
  · linear_combination legB z*ha
  · linear_combination -(legA z)*hb

private theorem corner_frame {z : ℝ} (hz : z ∈ Ioo 0 1) :
    cis (-S28.theta z)*normalFrame z = cornerHypDirection z ∧
    (atomB z*cis (-S28.theta z))*normalFrame z = legB z • cornerLegDirection z := by
  constructor
  · apply Complex.ext <;>
      simp only [cornerHypDirection,normalFrame,axisA,axisB,Complex.mul_re,Complex.mul_im,
        Complex.add_re,Complex.add_im,zero_add,add_zero,cis_re,cis_im,Real.cos_neg,Real.sin_neg,
        S28.theta_cos hz,S28.theta_sin hz] <;> ring
  · rw [corner_B hz]
    apply Complex.ext <;>
      simp only [cornerLegDirection,normalFrame,axisA,axisB,Complex.mul_re,Complex.mul_im,
        Complex.add_re,Complex.add_im,zero_add,add_zero,Complex.smul_re,Complex.smul_im,
        smul_eq_mul] <;> ring

def properSelection {k : ℕ} (arc : ArcSource k → ℕ) (j : ℕ)
    (initial : Bool) (σ : Fin 2) (s : Fin 3) : Finset (Fin (k+1)) :=
  Finset.univ.filter (fun i => if initial then arc (σ,i,s) ≤ j else j < arc (σ,i,s))

theorem proper_arc_force {z p q : ℝ} (hz : z ∈ Icc 0 1)
    {k : ℕ} (arc : ArcSource k → ℕ) (j : ℕ) (initial : Bool)
    (hN : ∀ i, ¬ (if initial then arc (1,i,0) ≤ j else j < arc (0,i,0)))
    (hX : ∀ i, ¬ (if initial then arc (0,i,1) ≤ j else j < arc (1,i,1)))
    (hE : ∀ i, ¬ (if initial then arc (1,i,2) ≤ j else j < arc (0,i,2))) :
    let sN := properSelection arc j initial (if initial then 0 else 1) 0
    let sX := properSelection arc j initial (if initial then 1 else 0) 1
    let sE := properSelection arc j initial (if initial then 0 else 1) 2
    let V := ∑ a : ArcSource k, (if (if initial then arc a ≤ j else j < arc a) then
      meshWeight p q k • forestVector z (meshNormal p q 1 a.1 a.2.1) a.2.2 else 0)
    ((if initial then -V else V)*normalFrame z) =
      arcOn p q sN (-normalFrame z) + arcOn p q sX (-axisB z) + arcOn p q sE (axisA z) := by
  intro sN sX sE V
  let w := meshWeight p q k
  let t (i : Fin (k+1)) := meshMidpoint p q k i.val
  have ha := (normalized_atoms hz).1
  have hb := (normalized_atoms hz).2
  have hInitial :
      (if initial then -V else V)*normalFrame z =
      ∑ i : Fin (k+1),
        ((if i ∈ sN then w • (cis (t i)*(-normalFrame z)) else 0) +
         (if i ∈ sX then w • (cis (t i)*(-axisB z)) else 0) +
         (if i ∈ sE then w • (cis (t i)*axisA z) else 0)) := by
    cases initial
    all_goals
      simp only [Bool.false_eq_true,if_true,if_false] at hN hX hE ⊢
      dsimp only [V,sN,sX,sE]
      rw [Fintype.sum_prod_type,Fin.sum_univ_two]
      simp only [Fintype.sum_prod_type]
      rw [← Finset.sum_add_distrib]
      try rw [← Finset.sum_neg_distrib]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_three,Fin.sum_univ_three]
      simp only [forestVector_eq hz,meshNormal,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons,one_mul,mul_one,
        neg_mul,mul_neg,if_true,if_false,zero_add,add_zero,zero_ne_one,one_ne_zero,reduceCtorEq,neg_neg,
        hN i,hX i,hE i,properSelection,Finset.mem_filter,Finset.mem_univ,true_and,Bool.false_eq_true]
      have negIf {P : Prop} [Decidable P] (u : ℂ) :
          -(if P then u else 0) = if P then -u else 0 := by by_cases hp : P <;> simp [hp]
      simp only [neg_add,negIf,add_mul,ite_mul,zero_mul,Complex.real_smul,neg_mul,mul_neg,neg_neg]
      have ha' : atomA z*cis (t i)*normalFrame z = cis (t i)*axisA z := by
        rw [mul_comm (atomA z) (cis (t i)),mul_assoc,ha]
      have hb' : atomB z*cis (t i)*normalFrame z = cis (t i)*axisB z := by
        rw [mul_comm (atomB z) (cis (t i)),mul_assoc,hb]
      dsimp only [t,w] at ha' hb' ⊢
      simp only [mul_assoc (↑(meshWeight p q k) : ℂ),ha',hb']
      abel
  rw [hInitial,Finset.sum_add_distrib,Finset.sum_add_distrib]
  have hsum (s : Finset (Fin (k+1))) (D : ℂ) :
      (∑ i : Fin (k+1), if i ∈ s then w • (cis (t i)*D) else 0) = arcOn p q s D := by
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun i => i ∈ s) = s := by ext i; simp
    rw [he]
    rfl
  rw [hsum,hsum,hsum]

theorem initial_atomic_proper {z l q τ : ℝ} (hz : z ∈ Ioo 0 1) (v : Fin 25 → ℕ) (j : ℕ)
    (hF : j < v 24) (hM : j < v 12) (hT : j < v 0)
    (hP : j < v 3) (hQ : j < v 8) (hJ : j < v 9) (hW : j < v 5) :
    let ν := cornerMass z l
    let c := splitMass q
    let d := c-legA z*ν
    let L := baseMass z l q
    let E := decide (v 15 ≤ j)
    let X := decide (v 20 ≤ j)
    let mask := initialMask E X
    (-(∑ a : AtomicSource, (if v (sourceLabel a) ≤ j then
      sourceForce z l q 1 (meshAtomWeights (L-d+τ) (d-τ) ν) c a else 0)))*normalFrame z =
      sideBase z d L true mask + cornerOffset z ν (decide (v 17 ≤ j)) (decide (v 21 ≤ j)) +
      τ • sideSlope z d L true mask := by
  intro ν c d L E X mask
  rw [add_right_comm, show mask = initialMask E X from rfl,S28.initial_mask_force]
  have hz' : z ∈ Icc 0 1 := ⟨hz.1.le,hz.2.le⟩
  have ha := (normalized_atoms hz').1
  have hb := (normalized_atoms hz').2
  obtain ⟨hh,hx⟩ := corner_frame hz
  simp only [Complex.real_smul] at hx
  have hθ : Real.arcsin (legB z) = S28.theta z := rfl
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Fin.succ_zero_eq_one,sourceForce,sourceLabel,labelOf,forestVector_eq hz',forestNormal,forestAngle,
    meshAtomWeights,cis_pi,hθ,show Real.pi-S28.theta z = -S28.theta z+Real.pi by ring,cis_add_pi,
    not_le.mpr hF,not_le.mpr hM,not_le.mpr hT,not_le.mpr hP,not_le.mpr hQ,not_le.mpr hJ,not_le.mpr hW,
    E,X,cornerOffset,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
  have hn {P : Prop} [Decidable P] {a : ℂ} :
      -(if P then a else 0) = if P then -a else 0 := by by_cases hp : P <;> simp [hp]
  have hx' : atomB z*(cis (-S28.theta z)*normalFrame z) = (legB z : ℂ)*cornerLegDirection z := by
    rw [← mul_assoc]
    exact hx
  have hx'' : atomB z*cornerHypDirection z = (legB z : ℂ)*cornerLegDirection z :=
    hh ▸ hx'
  simp only [neg_add,hn,add_mul,ite_mul,zero_mul,neg_mul,mul_neg,neg_neg,mul_assoc,ha,hb,hh,hx'']
  split_ifs <;> simp [d,L,c,ν,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul] <;> ring

theorem terminal_atomic_proper {z l q τ : ℝ} (hz : z ∈ Ioo 0 1) (v : Fin 25 → ℕ) (j : ℕ)
    (hF : v 24 ≤ j) (hM : v 12 ≤ j) (hr : v 15 ≤ j) (hs : v 20 ≤ j)
    (hH : v 21 ≤ j) (hU : v 17 ≤ j) :
    let ν := cornerMass z l
    let c := splitMass q
    let d := c-legA z*ν
    let L := baseMass z l q
    let X := decide (j < v 8)
    let E := decide (j < v 3)
    let T := decide (j < v 0)
    let mask := terminalMask X E T
    (∑ a : AtomicSource, (if j < v (sourceLabel a) then
      sourceForce z l q 1 (meshAtomWeights (L-d+τ) (d-τ) ν) c a else 0))*normalFrame z =
      sideBase z d L false mask + cornerOffset z ν (decide (j < v 5)) (decide (j < v 9)) +
      τ • sideSlope z d L false mask := by
  intro ν c d L X E T mask
  rw [add_right_comm, show mask = terminalMask X E T from rfl,S28.terminal_mask_force]
  have hz' : z ∈ Icc 0 1 := ⟨hz.1.le,hz.2.le⟩
  have ha := (normalized_atoms hz').1
  have hb := (normalized_atoms hz').2
  obtain ⟨hh,hx⟩ := corner_frame hz
  have hca : atomA z * cis (-S28.theta z) = (legA z : ℂ) := by
    apply Complex.ext <;>
      simp only [atomA,Complex.mul_re,Complex.mul_im,cis_re,cis_im,Real.cos_neg,Real.sin_neg,
        S28.theta_cos hz,S28.theta_sin hz,Complex.ofReal_re,Complex.ofReal_im]
    · linear_combination legA z*legB_sq hz.1.le
    · linear_combination legB z*legA_sq hz.2.le
  simp only [Complex.real_smul] at hx
  have hθ : Real.arcsin (legB z) = S28.theta z := rfl
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Fin.succ_zero_eq_one,sourceForce,sourceLabel,labelOf,forestVector_eq hz',forestNormal,forestAngle,
    meshAtomWeights,cis_pi,hθ,show Real.pi-S28.theta z = -S28.theta z+Real.pi by ring,cis_add_pi,
    not_lt.mpr hF,not_lt.mpr hM,not_lt.mpr hr,not_lt.mpr hs,not_lt.mpr hH,not_lt.mpr hU,
    E,X,T,cornerOffset,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
  have hx' : atomB z*(cis (-S28.theta z)*normalFrame z) = (legB z : ℂ)*cornerLegDirection z := by
    rw [← mul_assoc]
    exact hx
  have hca' : atomA z*(cis (-S28.theta z)*normalFrame z) = (legA z : ℂ)*normalFrame z := by
    rw [← mul_assoc,hca]
  have hx'' : atomB z*cornerHypDirection z = (legB z : ℂ)*cornerLegDirection z :=
    hh ▸ hx'
  have hca'' : atomA z*cornerHypDirection z = (legA z : ℂ)*normalFrame z := hh ▸ hca'
  have haxis : axisA z = normalFrame z-axisB z := by unfold normalFrame; abel
  simp only [add_mul,sub_mul,ite_mul,zero_mul,neg_mul,mul_neg,neg_neg,mul_assoc,ha,hb,hh,hx'',hca'',haxis]
  split_ifs <;> simp [d,L,c,ν,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul] <;> ring

end Bellman.SO2.S27
