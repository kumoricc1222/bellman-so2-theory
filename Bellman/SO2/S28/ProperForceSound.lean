import Bellman.SO2.S28.ProperForceCheck
import Bellman.SO2.S28.AForceIdentity
import Bellman.SO2.ArcBins

/-! Interpret the exact numerical force boxes in the physical leg frame. -/

namespace Bellman.SO2.S28

open Set
open RationalInterval (Expression)
open RationalInterval.Expression
open ComplexInterval

noncomputable def axisA (z : ℝ) : ℂ := ⟨0,legA z⟩
noncomputable def axisB (z : ℝ) : ℂ := ⟨legB z,0⟩
noncomputable def normalFrame (z : ℝ) : ℂ := axisA z+axisB z

theorem norm_normalFrame {z : ℝ} (hz : z ∈ parameterBand) : ‖normalFrame z‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  have hz0 : 0 ≤ z := by linarith only [hz.1]
  have hz1 : z ≤ 1 := by linarith only [hz.2]
  simp only [normalFrame,axisA,axisB,Complex.add_re,Complex.add_im,zero_add,add_zero]
  nlinarith only [legs_sq hz0 hz1]

theorem normalized_atoms {z : ℝ} (hz : z ∈ parameterBand) :
    atomA z*normalFrame z = axisA z ∧ atomB z*normalFrame z = axisB z := by
  have ha := legA_sq (show z ≤ 1 by linarith only [hz.2])
  have hb := legB_sq (show 0 ≤ z by linarith only [hz.1])
  constructor <;> apply Complex.ext <;>
    simp only [atomA,atomB,axisA,axisB,normalFrame,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,add_zero,zero_add]
  · linear_combination -legB z*ha
  · linear_combination legA z*hb
  · linear_combination legB z*ha
  · linear_combination -(legA z)*hb

def ForceBoxes.Contains (bs : ForceBoxes) (z c Λ : ℝ) : Prop :=
  bs.a.Contains (legA z) ∧ bs.b.Contains (legB z) ∧ bs.c.Contains c ∧ bs.lambda.Contains Λ

theorem ProperRow.forceBoxes_sound (z : Icc e27 S29.e28) {r : ProperRow} {bs : ForceBoxes}
    (hz : r.box.Contains (z : ℝ)) (hs : r.rootBox.Contains (branchS z))
    (hc : r.forceBoxes = some bs) :
    bs.Contains z (splitMass (branchAngles z).2)
      (forestMass z (branchAngles z).1 (branchAngles z).2) := by
  let X := GridInterval.round r.box
  let Y := GridInterval.round r.rootBox
  let EC : RationalInterval.Expression := 0-2*Sq
  let EL : RationalInterval.Expression := (2*B*Cp-B*Cq-3*A*Sq)/A
  change (do let a ← gridBounds X Y A
             let b ← gridBounds X Y B
             let c ← gridBounds X Y EC
             let l ← gridBounds X Y EL
             some ⟨a,b,c,l⟩) = some bs at hc
  cases ha : gridBounds X Y A <;> cases hb : gridBounds X Y B <;>
    cases hc' : gridBounds X Y EC <;> cases hl : gridBounds X Y EL <;>
    simp only [ha,hb,hc',hl,Option.bind,bind,Option.some.injEq,reduceCtorEq] at hc
  rename_i Ai Bi Ci Li
  subst bs
  have hX := GridInterval.round_sound hz
  have hY := GridInterval.round_sound hs
  have hA := grid_sound hX hY A ha
  have hB := grid_sound hX hY B hb
  have hC := grid_sound hX hY EC hc'
  have hL := grid_sound hX hY EL hl
  have hband := e27_e28_subset_parameterBand z.2
  have hroot := branchS_spec z
  have hi : branchS z ∈ Icc 0 (legB z) :=
    ⟨(collapsedS_pos hband).le.trans hroot.1.1,hroot.1.2⟩
  have hv (x : ℝ) :
      value (z : ℝ) x Sq = qSin z x ∧ value (z : ℝ) x Cq = qCos z x ∧
        value (z : ℝ) x Cp = pCos x := by
    simp [Expression.value,Sq,Cq,Cp,Z,S,A,B,Dq,qSin,qCos,pCos,qDen,legA,legB,pow_two]
  have hCeq : value (z : ℝ) (branchS z) EC = splitMass (branchAngles z).2 := by
    change (0 : ℚ) - ((2 : ℚ) : ℝ)*value (z : ℝ) (branchS z) Sq =
      -2*Real.sin (secondAngle z (branchS z))
    rw [(hv _).1,sin_secondAngle hband hi]
    norm_num
  have hLeq : value (z : ℝ) (branchS z) EL =
      forestMass z (branchAngles z).1 (branchAngles z).2 := by
    unfold forestMass
    change _ = (2*legB z*Real.cos (firstAngle (branchS z))-
      legB z*Real.cos (secondAngle z (branchS z))-3*legA z*Real.sin (secondAngle z (branchS z)))/legA z
    rw [cos_firstAngle,cos_secondAngle hband hi,sin_secondAngle hband hi]
    simp only [EL,Expression.value]
    rw [(hv _).1,(hv _).2.1,(hv _).2.2]
    norm_num [A,B,Z,legA,legB,Expression.value]
  rw [hCeq] at hC
  rw [hLeq] at hL
  exact ⟨by simpa [A,Z,Expression.value,legA] using hA,
    by simpa [B,Z,Expression.value,legB] using hB,hC,hL⟩

theorem imagBox_sound {I : GridInterval} {a : ℝ} (h : I.Contains a) :
    (imagBox I).Contains ⟨0,a⟩ :=
  ⟨by simpa only [Rat.cast_zero] using GridInterval.point_sound 0,h⟩

def ComplexIntervalPairContains (box : ComplexInterval × ComplexInterval) (v : ℂ × ℂ) : Prop :=
  box.1.Contains v.1 ∧ box.2.Contains v.2

noncomputable def initialAtomValues (z c Λ : ℝ) : List (ℂ × ℂ) :=
  [((Λ-c) • axisA z, axisA z),(-(c • axisB z),axisB z)]

noncomputable def terminalAtomValues (z c Λ : ℝ) : List (ℂ × ℂ) :=
  [(-((Λ-c) • axisB z),-axisB z),(c • axisA z,-axisA z),
    ((Λ-2*c) • normalFrame z,normalFrame z)]

section forceAtoms
variable {bs : ForceBoxes} {z c Λ : ℝ} (h : bs.Contains z c Λ)
include h

private theorem axisA_sound : (imagBox bs.a).Contains (axisA z) := imagBox_sound h.1

private theorem axisB_sound : (realBox bs.b).Contains (axisB z) := ofReal_sound h.2.1

private theorem normal_sound : bs.normal.Contains (normalFrame z) := by
  refine ⟨?_,?_⟩
  · simpa [ForceBoxes.normal,normalFrame,axisA,axisB] using h.2.1
  · simpa [ForceBoxes.normal,normalFrame,axisA,axisB] using h.1

theorem initialAtoms_sound :
    List.Forall₂ ComplexIntervalPairContains bs.initialAtoms (initialAtomValues z c Λ) := by
  have ha := axisA_sound h
  have hb := axisB_sound h
  have hc := h.2.2.1
  have hl := h.2.2.2
  have hx : (Λ-c) • axisA z = ⟨0,(Λ-c)*legA z⟩ := by
    apply Complex.ext <;> simp [axisA,Complex.smul_im,Complex.smul_re]
  have hy : -(c • axisB z) = ((-(c*legB z) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [axisB,Complex.smul_im,Complex.smul_re]
  refine .cons ⟨?_,ha⟩ (.cons ⟨?_,hb⟩ .nil)
  · change (imagBox _).Contains ((Λ-c) • axisA z)
    rw [hx]
    exact imagBox_sound (GridInterval.mul_sound (GridInterval.sub_sound hl hc) h.1)
  · change (realBox _).Contains (-(c • axisB z))
    rw [hy]
    exact ofReal_sound (GridInterval.neg_sound (GridInterval.mul_sound hc h.2.1))

theorem terminalAtoms_sound :
    List.Forall₂ ComplexIntervalPairContains bs.terminalAtoms (terminalAtomValues z c Λ) := by
  have ha := axisA_sound h
  have hb := axisB_sound h
  have hc := h.2.2.1
  have hl := h.2.2.2
  have hn := normal_sound h
  have hx : -((Λ-c) • axisB z) = ((-((Λ-c)*legB z) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [axisB,Complex.smul_im,Complex.smul_re]
  have hy : c • axisA z = ⟨0,c*legA z⟩ := by
    apply Complex.ext <;> simp [axisA,Complex.smul_im,Complex.smul_re]
  refine .cons ⟨?_,?_⟩ (.cons ⟨?_,?_⟩ (.cons ⟨?_,hn⟩ .nil))
  · change (realBox _).Contains (-((Λ-c) • axisB z))
    rw [hx]
    exact ofReal_sound (GridInterval.neg_sound
        (GridInterval.mul_sound (GridInterval.sub_sound hl hc) h.2.1))
  · change (realBox bs.b.neg).Contains (-axisB z)
    have he : -axisB z = ((-legB z : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [axisB]
    rw [he]
    exact ofReal_sound (GridInterval.neg_sound h.2.1)
  · change (imagBox _).Contains (c • axisA z)
    rw [hy]
    exact imagBox_sound (GridInterval.mul_sound hc h.1)
  · change (imagBox bs.a.neg).Contains (-axisA z)
    have he : -axisA z = ⟨0,-legA z⟩ := by apply Complex.ext <;> simp [axisA]
    rw [he]
    exact imagBox_sound (GridInterval.neg_sound h.1)
  · exact smul_sound (GridInterval.sub_sound hl (GridInterval.mul_sound (by
      simpa only [Rat.cast_ofNat] using GridInterval.point_sound 2) hc)) hn

end forceAtoms

noncomputable def atomValueSum (atoms : List ℂ) (mask : ℕ) : ℂ :=
  match atoms with
  | [] => 0
  | x :: xs => if mask%2=0 then atomValueSum xs (mask/2) else x+atomValueSum xs (mask/2)

theorem atomSum_sound {L : List ComplexInterval} {R : List ℂ}
    (h : List.Forall₂ ComplexInterval.Contains L R) (m : ℕ) :
    (atomSum L m).Contains (atomValueSum R m) := by
  induction h generalizing m with
  | nil => exact ofReal_sound (by simpa only [Rat.cast_zero] using GridInterval.point_sound 0)
  | @cons x y xs ys hxy htail ih =>
    by_cases he : m%2 = 0
    · simpa only [atomSum,atomValueSum,he,if_true] using ih (m/2)
    · simpa only [atomSum,atomValueSum,he,if_false] using add_sound hxy (ih (m/2))

end Bellman.SO2.S28
