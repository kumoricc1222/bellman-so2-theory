import Bellman.SO2.S27.FiniteCutCheck
import Bellman.SO2.S28.Support

/-! Integer boxes for the finite forests. A complete forest balances to zero,
so a two-contact cut is evaluated using the negative missing contact. -/
namespace Bellman.SO2.S27

open Set ComplexInterval

set_option maxHeartbeats 2500000

structure ForestBoxes where
  a : GridInterval
  b : GridInterval
  p : ComplexInterval
  q : ComplexInterval

def ForestBoxes.Contains (B : ForestBoxes) (z l q : ℝ) : Prop :=
  B.a.Contains (legA z) ∧ B.b.Contains (legB z) ∧
    B.p.Contains (cis (entryAngle z l)) ∧ B.q.Contains (cis q)

private def zeroBox : ComplexInterval := ofReal (GridInterval.point 0)

private def oneBox : ComplexInterval := ofReal (GridInterval.point 1)

private def imaginaryBox : ComplexInterval := ⟨GridInterval.point 0,GridInterval.point 1⟩

private theorem zeroBox_sound : zeroBox.Contains 0 :=
  ofReal_sound (by simpa only [Rat.cast_zero] using GridInterval.point_sound 0)

private theorem oneBox_sound : oneBox.Contains 1 :=
  ofReal_sound (by simpa only [Rat.cast_one] using GridInterval.point_sound 1)

private theorem imaginaryBox_sound : imaginaryBox.Contains Complex.I := by
  exact ⟨by simpa using GridInterval.point_sound 0,by simpa using GridInterval.point_sound 1⟩

def ForestBoxes.normal (B : ForestBoxes) (f : Fin 10) : ComplexInterval :=
  let n₀ : ComplexInterval := ⟨B.a,B.b.neg⟩
  let nη := imaginaryBox.mul n₀
  (![oneBox,oneBox.neg,n₀,n₀.neg,B.q,B.q.neg,B.p,B.p.neg,nη,nη.neg] : Fin 10 → ComplexInterval) f

theorem ForestBoxes.normal_sound {B : ForestBoxes} {z l q : ℝ}
    (hz : z ∈ Ioo 0 1) (h : B.Contains z l q) (f : Fin 10) :
    (B.normal f).Contains (forestNormal z l q 1 f) := by
  let n₀ : ComplexInterval := ⟨B.a,B.b.neg⟩
  let nη := imaginaryBox.mul n₀
  let θ := S28.theta z
  have hθ : n₀.Contains (cis (-θ)) := by
    change B.a.Contains (cis (-S28.theta z)).re ∧ B.b.neg.Contains (cis (-S28.theta z)).im
    exact ⟨by simpa only [cis_re,Real.cos_neg,S28.theta_cos hz] using h.1,
      by simpa only [cis_im,Real.sin_neg,S28.theta_sin hz] using GridInterval.neg_sound h.2.1⟩
  have hI : cis (Real.pi/2) = Complex.I := by apply Complex.ext <;> simp
  have hη : nη.Contains (cis (Real.pi/2-θ)) := by
    rw [sub_eq_add_neg,cis_add,hI]
    exact mul_sound imaginaryBox_sound hθ
  fin_cases f
  · change oneBox.Contains (cis 0*1)
    simpa only [cis_zero,mul_one] using oneBox_sound
  · change oneBox.neg.Contains (cis Real.pi*1)
    simpa only [cis_pi,mul_one] using neg_sound oneBox_sound
  · change n₀.Contains (cis (-θ)*1)
    simpa only [mul_one] using hθ
  · change n₀.neg.Contains (cis (Real.pi-θ)*1)
    rw [show Real.pi-θ = -θ+Real.pi by ring,cis_add_pi,mul_one]
    exact neg_sound hθ
  · change B.q.Contains (cis q*1)
    simpa only [mul_one] using h.2.2.2
  · change B.q.neg.Contains (cis (q+Real.pi)*1)
    simpa only [cis_add_pi,mul_one] using neg_sound h.2.2.2
  · change B.p.Contains (cis (entryAngle z l)*1)
    simpa only [mul_one] using h.2.2.1
  · change B.p.neg.Contains (cis (entryAngle z l+Real.pi)*1)
    simpa only [cis_add_pi,mul_one] using neg_sound h.2.2.1
  · change nη.Contains (cis (Real.pi/2-θ)*1)
    simpa only [mul_one] using hη
  · change nη.neg.Contains (cis (Real.pi+Real.pi/2-θ)*1)
    rw [show Real.pi+Real.pi/2-θ = (Real.pi/2-θ)+Real.pi by ring,cis_add_pi,mul_one]
    exact neg_sound hη

def ForestBoxes.vector (B : ForestBoxes) (f : Fin 10) (i : Fin 3) : ComplexInterval :=
  let N := B.normal f
  let X : ComplexInterval := ⟨B.b.neg,B.a⟩
  let E : ComplexInterval := ⟨B.a.neg,B.b.neg⟩
  (![N,(X.mul N).smul B.b,(E.mul N).smul B.a] : Fin 3 → ComplexInterval) i

theorem ForestBoxes.vector_sound {B : ForestBoxes} {z l q : ℝ}
    (hz : z ∈ Ioo 0 1) (h : B.Contains z l q) (f : Fin 10) (i : Fin 3) :
    (B.vector f i).Contains (forestVector z (forestNormal z l q 1 f) i) := by
  have hn := B.normal_sound hz h f
  have hx : (⟨B.b.neg,B.a⟩ : ComplexInterval).Contains (firstNormal (legA z) (legB z)) :=
    ⟨GridInterval.neg_sound h.2.1,h.1⟩
  have he : (⟨B.a.neg,B.b.neg⟩ : ComplexInterval).Contains (secondNormal (legA z) (legB z)) :=
    ⟨GridInterval.neg_sound h.1,GridInterval.neg_sound h.2.1⟩
  fin_cases i
  · exact hn
  · exact smul_sound h.2.1 (mul_sound hx hn)
  · exact smul_sound h.1 (mul_sound he hn)

def visitBit (mask : ℕ) (f : Fin 10) (i : Fin 3) : Bool := mask.testBit (labelOf f i).val

private def balancedCut (a b c : Bool) (v : Fin 3 → ComplexInterval) : ComplexInterval :=
  match a,b,c with
  | false,false,false | true,true,true => zeroBox
  | true,false,false => v 0
  | false,true,false => v 1
  | false,false,true => v 2
  | false,true,true => (v 0).neg
  | true,false,true => (v 1).neg
  | true,true,false => (v 2).neg

private theorem balancedCut_sound {v : Fin 3 → ComplexInterval} {vR : Fin 3 → ℂ}
    (hv : ∀ i, (v i).Contains (vR i)) (hb : vR 0+vR 1+vR 2 = 0) (a b c : Bool) :
    (balancedCut a b c v).Contains
      ((if a then vR 0 else 0)+(if b then vR 1 else 0)+(if c then vR 2 else 0)) := by
  have h₀ : vR 1+vR 2 = -vR 0 := by linear_combination hb
  have h₁ : vR 0+vR 2 = -vR 1 := by linear_combination hb
  have h₂ : vR 0+vR 1 = -vR 2 := by linear_combination hb
  cases a <;> cases b <;> cases c <;>
    simp only [balancedCut,Bool.false_eq_true,if_false,if_true,zero_add,add_zero,hb,h₀,h₁,h₂,neg_add_cancel]
  all_goals first | exact zeroBox_sound | exact hv _ | exact neg_sound (hv _)

def ForestBoxes.cut (B : ForestBoxes) (mask : ℕ) (w : Fin 10 → ℚ) (split : ℚ) : ComplexInterval :=
  let splitLoad := if mask.testBit 24 then
      if mask.testBit 0 then zeroBox else ofReal (GridInterval.point split)
    else if mask.testBit 0 then ofReal (GridInterval.point (-split)) else zeroBox
  (sumBoxes ((List.finRange 10).map fun f =>
    (balancedCut (visitBit mask f 0) (visitBit mask f 1) (visitBit mask f 2) (B.vector f)).smul
      (GridInterval.point (w f)))).add splitLoad

private theorem forall₂_boxes {ι : Type*} (xs : List ι) {B : ι → ComplexInterval} {v : ι → ℂ}
    (h : ∀ i, (B i).Contains (v i)) : List.Forall₂ ComplexInterval.Contains (xs.map B) (xs.map v) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (h x) ih

theorem ForestBoxes.cut_sound {B : ForestBoxes} {z l q : ℝ} (hz : z ∈ Ioo 0 1)
    (h : B.Contains z l q) (mask : ℕ) (w : Fin 10 → ℚ) (split : ℚ) :
    (B.cut mask w split).Contains (prefixForce z l q 1 (fun f => w f) split mask) := by
  let v (f : Fin 10) := forestVector z (forestNormal z l q 1 f)
  let val (f : Fin 10) : ℂ := (w f : ℝ) •
    ((if visitBit mask f 0 then v f 0 else 0)+(if visitBit mask f 1 then v f 1 else 0)+
      (if visitBit mask f 2 then v f 2 else 0))
  have enclosure (f : Fin 10) : ((balancedCut (visitBit mask f 0) (visitBit mask f 1)
      (visitBit mask f 2) (B.vector f)).smul (GridInterval.point (w f))).Contains (val f) :=
    by
      have hb := forestVector_balance (show z ∈ Icc 0 1 from ⟨hz.1.le,hz.2.le⟩) (forestNormal z l q 1 f)
      rw [Fin.sum_univ_three] at hb
      exact smul_sound (GridInterval.point_sound _) (balancedCut_sound (B.vector_sound hz h f) hb _ _ _)
  have hf := sumBoxes_sound (forall₂_boxes (List.finRange 10) enclosure)
  rw [list_signed_sum _ _ (List.nodup_finRange _),
    show (List.finRange 10).toFinset = Finset.univ by ext; simp] at hf
  have split_sound :
      (if mask.testBit 24 then if mask.testBit 0 then zeroBox else ofReal (GridInterval.point split)
      else if mask.testBit 0 then ofReal (GridInterval.point (-split)) else zeroBox).Contains
      ((if mask.testBit 24 then ((split : ℝ):ℂ) else 0)+(if mask.testBit 0 then -((split : ℝ):ℂ) else 0)) := by
    cases h24 : mask.testBit 24 <;> cases h0 : mask.testBit 0 <;>
      simp only [h24,h0,Bool.false_eq_true,if_false,if_true,zero_add,add_zero,add_neg_cancel]
    · exact zeroBox_sound
    · simpa only [Rat.cast_neg,Complex.ofReal_neg] using ofReal_sound (GridInterval.point_sound (-split))
    · exact ofReal_sound (GridInterval.point_sound split)
    · exact zeroBox_sound
  have hex := add_sound hf split_sound
  unfold prefixForce
  rw [forceAtLabel_cut,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have heq (f : Fin 10) : (∑ i : Fin 3, if mask.testBit
      (sourceLabel (Sum.inl (f,i))).val = true then
      sourceForce z l q 1 (fun f => w f) split (.inl (f,i)) else 0) = val f := by
    rw [Fin.sum_univ_three]
    change ((if visitBit mask f 0 then (w f : ℝ) • v f 0 else 0)+
      (if visitBit mask f 1 then (w f : ℝ) • v f 1 else 0)+
      (if visitBit mask f 2 then (w f : ℝ) • v f 2 else 0)) = val f
    by_cases he0 : visitBit mask f 0 = true <;>
      by_cases he1 : visitBit mask f 1 = true <;> by_cases he2 : visitBit mask f 2 = true <;>
      simp [val,he0,he1,he2,smul_add]
  simp_rw [heq]
  simp only [sourceLabel,sourceForce,Matrix.cons_val_zero,Matrix.cons_val_one,
    Complex.real_smul,mul_one]
  exact hex

private def gridAbs (I : GridInterval) : ℤ := max (-I.lo) I.hi

private theorem gridAbs_sound {I : GridInterval} {x : ℝ} (h : I.Contains x) :
    |x| ≤ (gridAbs I : ℝ)/GridInterval.scale := by
  obtain ⟨hl,hh⟩ := GridInterval.contains_iff.mp h
  rw [abs_le]
  have hL : ((-I.lo : ℤ) : ℝ) ≤ (gridAbs I : ℝ) := by exact_mod_cast le_max_left _ _
  have hH : (I.hi : ℝ) ≤ (gridAbs I : ℝ) := by exact_mod_cast le_max_right _ _
  have hn : -((gridAbs I : ℝ)/GridInterval.scale) ≤ (I.lo : ℝ)/GridInterval.scale := by
    rw [← neg_div]
    apply div_le_div_of_nonneg_right _ GridInterval.grid_positive.le
    push_cast at hL
    linarith only [hL]
  exact ⟨hn.trans hl,hh.trans (div_le_div_of_nonneg_right hH GridInterval.grid_positive.le)⟩

def unitBox (B : ComplexInterval) : Bool :=
  decide (gridAbs B.re ^ 2 + gridAbs B.im ^ 2 ≤ GridInterval.scale ^ 2)

theorem unitBox_sound {B : ComplexInterval} {x : ℂ} (hx : B.Contains x) (hc : unitBox B = true) :
    ‖x‖ ≤ 1 := by
  have hre := gridAbs_sound hx.1
  have him := gridAbs_sound hx.2
  have hsq (r a : ℝ) (h : |r| ≤ a/GridInterval.scale) :
      r^2*GridInterval.scale^2 ≤ a^2 := by
    have h' := (le_div_iff₀ GridInterval.grid_positive).mp h
    have hh := (sq_le_sq₀ (mul_nonneg (abs_nonneg _) GridInterval.grid_positive.le)
      ((mul_nonneg (abs_nonneg _) GridInterval.grid_positive.le).trans h')).mpr h'
    simpa only [mul_pow,sq_abs] using hh
  have hA : ((gridAbs B.re : ℤ) : ℝ)^2 + ((gridAbs B.im : ℤ) : ℝ)^2 ≤
      (GridInterval.scale : ℝ)^2 := by
    exact_mod_cast (of_decide_eq_true hc : gridAbs B.re^2+gridAbs B.im^2 ≤ GridInterval.scale^2)
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply,one_pow]
  have hpos : 0 < (GridInterval.scale : ℝ)^2 := pow_pos GridInterval.grid_positive _
  apply le_of_mul_le_mul_right _ hpos
  nlinarith only [hsq x.re (gridAbs B.re) hre,hsq x.im (gridAbs B.im) him,hA]

theorem ForestBoxes.checked_cut_le {B : ForestBoxes} {z l q : ℝ} (hz : z ∈ Ioo 0 1)
    (h : B.Contains z l q) (mask : ℕ) (w : Fin 10 → ℚ) (split : ℚ)
    (hc : unitBox (B.cut mask w split) = true) {n : ℂ} (hn : ‖n‖ = 1) :
    ‖prefixForce z l q n (fun f => w f) split mask‖ ≤ 1 := by
  have hnorm := unitBox_sound (B.cut_sound hz h mask w split) hc
  simp only [prefixForce,forceAtLabel_in_frame z l q n _ _,←Finset.sum_mul,norm_mul,hn,mul_one]
  exact hnorm

end Bellman.SO2.S27
