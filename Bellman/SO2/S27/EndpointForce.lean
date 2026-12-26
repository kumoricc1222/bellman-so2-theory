import Bellman.SO2.S27.LeftEndpoint
import Bellman.SO2.S27.OrderMasks

namespace Bellman.SO2.S27
open Set
open scoped ENNReal

noncomputable def leftC : ℝ := (Real.sqrt 6 - Real.sqrt 2)/2

noncomputable def relativeWeight (f : Fin 10) : ℝ :=
  (![1+Real.sqrt 3/2,1-Real.sqrt 3/2,1,1,0,0,0,0,0,0] : Fin 10 → ℝ) f

noncomputable def leftWeight (f : Fin 10) : ℝ := leftC * relativeWeight f

private theorem sqrt3_sq : Real.sqrt 3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
private theorem sqrt3_le_two : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)

theorem leftWeight_nonneg (f : Fin 10) : 0 ≤ leftWeight f := by
  have ha : 0 ≤ leftC := by unfold leftC; exact div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by norm_num))) (by norm_num)
  apply mul_nonneg ha
  have hb := sqrt3_le_two
  have hc := Real.sqrt_nonneg 3
  fin_cases f <;> simp [relativeWeight] <;> linarith only [hb,hc]

theorem sum_leftWeight : ∑ f, leftWeight f = 4*leftC := by
  simp only [leftWeight,relativeWeight,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Fin.succ_zero_eq_one,Matrix.head_cons,Matrix.tail_cons,add_zero]
  ring

theorem leftMass_eq (z : Icc (1/4 : ℝ) S28.e27) (hz : (z:ℝ) = 1/4) :
    candidateMass z = 4*leftC := by
  have hA : legA z = Real.sqrt 3/2 := by
    rw [legA,hz,show (1:ℝ)-1/4=3/4 by norm_num,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3)]
    rw [show Real.sqrt 4 = 2 by rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hB : legB z = 1/2 := by
    rw [legB,hz,show (1/4:ℝ)=(1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hR : S28.radius z = Real.sqrt 3/4 := by rw [S28.radius,hA,hB]; ring
  have hpos : 0 < S28.radius z := by rw [hR]; positivity
  have hh := candidate_length_at_left z hz
  rw [length_candidate,length_eq_radius_mul_mass] at hh
  have hpos' : 0 < (3*Real.sqrt 2-Real.sqrt 6)/2 := by
    have h : Real.sqrt 6 < (3:ℝ)*Real.sqrt 2 :=
      (sq_lt_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp (by
        rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        norm_num)
    linarith only [h]
  have hnonneg : 0 ≤ S28.radius z * candidateMass z := by
    by_contra! hf
    rw [ENNReal.ofReal_of_nonpos hf.le] at hh
    exact (ENNReal.ofReal_pos.mpr hpos').ne' hh.symm
  have he := congrArg ENNReal.toReal hh
  rw [ENNReal.toReal_ofReal hnonneg,ENNReal.toReal_ofReal hpos'.le] at he
  have hs2 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]; norm_num
  have hs6 : Real.sqrt 3 * Real.sqrt 6 = 3*Real.sqrt 2 := by
    rw [← hs2,← mul_assoc,← pow_two,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  apply mul_left_cancel₀ hpos.ne'
  rw [he,hR,leftC]
  linear_combination hs2/2-hs6/2

/-- A coefficient pair represents `a+b√3` in the endpoint force. -/
abbrev Quadratic := ℚ × ℚ

noncomputable def Quadratic.val (u : Quadratic) : ℝ := u.1 + u.2*Real.sqrt 3

def Quadratic.plus (u v : Quadratic) : Quadratic := (u.1+v.1,u.2+v.2)

def Quadratic.times (u v : Quadratic) : Quadratic :=
  (u.1*v.1+3*u.2*v.2,u.1*v.2+u.2*v.1)

theorem Quadratic.plus_val (u v : Quadratic) : (u.plus v).val = u.val+v.val := by
  simp [Quadratic.plus,Quadratic.val]; ring

theorem Quadratic.times_val (u v : Quadratic) : (u.times v).val = u.val*v.val := by
  simp [Quadratic.times,Quadratic.val]
  linear_combination -(u.2:ℝ)*(v.2:ℝ)*sqrt3_sq

private def load (j : Fin 25) : Quadratic × Quadratic :=
  if j = 0 then ((0,1),(0,0))
  else if j = 3 then ((3/4,-3/8),(-3/8,1/4))
  else if j = 5 then ((0,0),(1/2,0))
  else if j = 8 then ((-1/4,-1/8),(3/8,1/4))
  else if j = 9 then ((0,-1/2),(1/2,0))
  else if j = 12 then ((-1,0),(0,0))
  else if j = 15 then ((-3/4,-3/8),(-3/8,-1/4))
  else if j = 17 then ((0,0),(-1/2,0))
  else if j = 20 then ((1/4,-1/8),(3/8,-1/4))
  else if j = 21 then ((0,1/2),(-1/2,0))
  else if j = 24 then ((1,0),(0,0)) else ((0,0),(0,0))

noncomputable def quadraticComplex (u : Quadratic × Quadratic) : ℂ := ⟨u.1.val,u.2.val⟩

private theorem scaled_force (z l q : ℝ) (n : ℂ) (j : Fin 25) :
    forceAtLabel z l q n leftWeight leftC j = leftC • forceAtLabel z l q n relativeWeight 1 j := by
  unfold forceAtLabel
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases i with
  | inl fi =>
    rcases fi with ⟨f,i⟩
    by_cases h : sourceLabel (.inl (f,i)) = j <;> simp [h,sourceForce,leftWeight,smul_smul,mul_assoc]
  | inr f =>
    by_cases h : sourceLabel (.inr f) = j <;> fin_cases f <;>
      simp [h,sourceForce,smul_neg]

set_option maxHeartbeats 0 in
private theorem load_correct (j : Fin 25) :
    forceAtLabel (1/4) 0 0 1 relativeWeight 1 j = quadraticComplex (load j) := by
  have hA : legA (1/4:ℝ) = Real.sqrt 3/2 := by
    rw [legA,show (1:ℝ)-1/4=3/4 by norm_num,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3)]
    rw [show Real.sqrt 4 = 2 by rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hB : legB (1/4:ℝ) = 1/2 := by
    rw [legB,show (1/4:ℝ)=(1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have ht : Real.arcsin (legB (1/4:ℝ)) = Real.pi/6 := by
    rw [hB,← Real.sin_pi_div_six,Real.arcsin_sin] <;> linarith only [Real.pi_pos]
  have hc : cis (-(Real.pi/6)) = ⟨Real.sqrt 3/2,-(1:ℝ)/2⟩ := by
    apply Complex.ext <;> norm_num [cis_re,cis_im,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_six,Real.sin_pi_div_six]
  unfold forceAtLabel
  rw [Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_two]
  fin_cases j <;>
    simp (config := {maxSteps := 800000}) [sourceLabel,sourceForce,relativeWeight,labelOf,forestVector,
      forestNormal,forestAngle,ht,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,
      load,quadraticComplex,Quadratic.val,hA,hB,firstNormal,secondNormal,
      show Real.pi-Real.pi/6 = -(Real.pi/6)+Real.pi by ring,cis_add_pi,hc,cis_zero,cis_pi] <;>
    apply Complex.ext <;>
    norm_num [Complex.smul_re,Complex.smul_im,Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,Complex.neg_re,Complex.neg_im,smul_eq_mul,hA,hB,ht,show Real.arcsin (1/2:ℝ) = Real.pi/6 from hB ▸ ht,Real.cos_pi_div_six,
      Real.sin_pi_div_six] <;> ring_nf <;> norm_num [sqrt3_sq,show Real.sqrt 3^3 = 3*Real.sqrt 3 by
        rw [pow_succ,sqrt3_sq]] <;> ring

private theorem relative_force_independent (z l q : ℝ) (j : Fin 25) :
    forceAtLabel z l q 1 relativeWeight 1 j = forceAtLabel z 0 0 1 relativeWeight 1 j := by
  unfold forceAtLabel
  apply Finset.sum_congr rfl
  intro i _
  cases i with
  | inl fi =>
    rcases fi with ⟨f,i⟩
    fin_cases f <;> simp [sourceForce,relativeWeight,forestNormal,forestAngle]
  | inr f => rfl

def rawSum (xs : List (Fin 25)) : Quadratic × Quadratic :=
  match xs with
  | [] => ((0,0),(0,0))
  | j::js => ((load j).1.plus (rawSum js).1,(load j).2.plus (rawSum js).2)

private theorem rawSum_sound (xs : List (Fin 25)) :
    quadraticComplex (rawSum xs) = (xs.map (quadraticComplex ∘ load)).sum := by
  induction xs with
  | nil => apply Complex.ext <;> simp [rawSum,quadraticComplex,Quadratic.val]
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,← ih,Function.comp_apply]
    apply Complex.ext <;> simp [rawSum,quadraticComplex,Quadratic.plus_val]

def leftSquare (mask : ℕ) : Quadratic :=
  let v := rawSum (maskLabels mask)
  Quadratic.times (2,-1) ((v.1.times v.1).plus (v.2.times v.2))

private theorem leftC_sq : leftC ^ 2 = 2-Real.sqrt 3 := by
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h6 := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have hm : Real.sqrt 6 * Real.sqrt 2 = 2*Real.sqrt 3 := by
    rw [show Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]; norm_num]
    linear_combination (Real.sqrt 3)*h2
  unfold leftC
  linear_combination h2/4 + h6/4 - hm/2

def exactLeftCheck (mask : ℕ) : Bool :=
  let sq := leftSquare mask
  if 0 ≤ sq.2 then decide (sq.1+sq.2*(1732051/1000000) ≤ 1)
  else decide (sq.1+sq.2*(1732050/1000000) ≤ 1)

private theorem exactLeftCheck_sound {mask : ℕ} (h : exactLeftCheck mask = true) :
    (leftSquare mask).val ≤ 1 := by
  have hLo : (1732050/1000000 : ℝ) ≤ Real.sqrt 3 :=
    (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by rw [sqrt3_sq]; norm_num)
  have hHi : Real.sqrt 3 ≤ (1732051/1000000 : ℝ) :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by rw [sqrt3_sq]; norm_num)
  unfold exactLeftCheck at h
  dsimp only at h
  unfold Quadratic.val
  split at h
  · rename_i hs
    have hs' : 0 ≤ ((leftSquare mask).2 : ℝ) := by exact_mod_cast hs
    have hh : (((leftSquare mask).1+(leftSquare mask).2*(1732051/1000000) : ℚ):ℝ) ≤ 1 :=
      by exact_mod_cast (of_decide_eq_true h)
    push_cast at hh
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hHi hs') _).trans hh
  · rename_i hs
    have hs' : ((leftSquare mask).2 : ℝ) ≤ 0 := by exact_mod_cast (lt_of_not_ge hs).le
    have hh : (((leftSquare mask).1+(leftSquare mask).2*(1732050/1000000) : ℚ):ℝ) ≤ 1 :=
      by exact_mod_cast (of_decide_eq_true h)
    push_cast at hh
    exact (add_le_add_left (mul_le_mul_of_nonpos_left hLo hs') _).trans hh

theorem exact_left_cut {n : ℂ} (hn : ‖n‖ = 1) (l q : ℝ) {mask : ℕ}
    (h : exactLeftCheck mask = true) :
    ‖prefixForce (1/4) l q n leftWeight leftC mask‖ ≤ 1 := by
  simp only [prefixForce,forceAtLabel_in_frame (1/4) l q n,← Finset.sum_mul,norm_mul,hn,mul_one,
    scaled_force,relative_force_independent,load_correct,← Finset.smul_sum]
  have hd : (maskLabels mask).toFinset = Finset.univ.filter (fun i : Fin 25 => mask.testBit i.val) := by
    ext i; simp [maskLabels]
  have hnd : (maskLabels mask).Nodup := (List.nodup_finRange _).filter _
  rw [← hd,← list_signed_sum _ _ hnd]
  change ‖leftC • ((maskLabels mask).map (quadraticComplex ∘ load)).sum‖ ≤ 1
  rw [← rawSum_sound]
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,quadraticComplex,one_pow]
  have hh := exactLeftCheck_sound h
  simp only [leftSquare,Quadratic.times_val,Quadratic.plus_val] at hh
  have he : Quadratic.val (2,-1) = leftC^2 := by rw [leftC_sq]; simp [Quadratic.val]; ring
  rw [he] at hh
  convert hh using 1 <;> ring

end Bellman.SO2.S27
