import Bellman.SO2.S27.RootEndpoints
import Bellman.SO2.S28.Interfaces

/-! Reconstruction of the S27 angular branch from its unique scalar root. -/

namespace Bellman.SO2.S27

open Set
open ScalarRoot (a b d v upper)

noncomputable def branchU (z : Icc (1/4 : ℝ) S28.e27) : ℝ :=
  Classical.choose (ScalarRoot.branch_existsUnique z.property).exists

theorem branchU_spec (z : Icc (1/4 : ℝ) S28.e27) :
    branchU z ∈ ScalarRoot.domain z ∧ ScalarRoot.residual z (branchU z) = 0 :=
  Classical.choose_spec (ScalarRoot.branch_existsUnique z.property).exists

noncomputable def qCoord (z u : ℝ) : ℝ :=
  2*z*u-a z*d z u

noncomputable def qCosine (z u : ℝ) : ℝ :=
  2*a z*b z*u+b z*d z u

noncomputable def branchAngles (z : Icc (1/4 : ℝ) S28.e27) : ℝ × ℝ :=
  (-Real.arcsin (branchU z), Real.arcsin (qCoord z (branchU z)))

private theorem param_upper (z : Icc (1/4 : ℝ) S28.e27) : (z : ℝ) ≤ 8/25 := by
  have h := z.property.2
  linarith only [h,S28.e27_mem_Ioo.2]

private theorem arg_bounds (z : Icc (1/4 : ℝ) S28.e27) :
    branchU z ∈ Icc 0 1 := by
  have hu := (branchU_spec z).1
  have hub : (upper : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  exact ⟨(Real.sqrt_nonneg _).trans hu.1,hu.2.trans hub⟩

theorem trig_of_branch (z : Icc (1/4 : ℝ) S28.e27) :
    Real.sin (branchAngles z).1 = -branchU z ∧
    Real.cos (branchAngles z).1 = v (branchU z) ∧
    Real.sin (branchAngles z).2 = qCoord z (branchU z) ∧
    Real.cos (branchAngles z).2 = qCosine z (branchU z) := by
  let s := branchU z
  have hh := arg_bounds z
  have hp := ScalarRoot.reconstructed_normal z.property.1 (param_upper z) (branchU_spec z).1
  change a z*qCosine z s+b z*qCoord z s = 2*b z*s ∧
    b z*qCosine z s-a z*qCoord z s = d z s ∧ qCosine z s^2+qCoord z s^2 = 1 at hp
  have hC : 0 ≤ qCosine z s := by
    unfold qCosine
    have ha : 0 ≤ a z := Real.sqrt_nonneg _
    have hb : 0 ≤ b z := Real.sqrt_nonneg _
    have hd : 0 ≤ d z s := Real.sqrt_nonneg _
    have hs : 0 ≤ s := hh.1
    positivity
  have hS : qCoord z s ∈ Icc (-1) 1 := by
    constructor
    · nlinarith only [hp.2.2,sq_nonneg (qCosine z s),sq_nonneg (qCoord z s+1)]
    · nlinarith only [hp.2.2,sq_nonneg (qCosine z s),sq_nonneg (qCoord z s-1)]
  change Real.sin (-Real.arcsin s) = -s ∧ Real.cos (-Real.arcsin s) = v s ∧
    Real.sin (Real.arcsin (qCoord z s)) = qCoord z s ∧
    Real.cos (Real.arcsin (qCoord z s)) = qCosine z s
  rw [Real.sin_neg, Real.cos_neg, Real.sin_arcsin (by linarith only [hh.1]) hh.2,
    Real.cos_arcsin,Real.sin_arcsin hS.1 hS.2,Real.cos_arcsin,
    show 1-qCoord z s^2 = qCosine z s^2 by linarith only [hp.2.2],
    Real.sqrt_sq hC]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem branch_solves_contacts (z : Icc (1/4 : ℝ) S28.e27) :
    S28.contactEquation z (branchAngles z).1 (branchAngles z).2 = 0 ∧
    S28.s27BalanceEquation z (branchAngles z).1 (branchAngles z).2 = 0 := by
  let s := branchU z
  let l := (branchAngles z).1
  let q := (branchAngles z).2
  have ht := trig_of_branch z
  change Real.sin l = -s ∧ Real.cos l = v s ∧
    Real.sin q = qCoord z s ∧ Real.cos q = qCosine z s at ht
  have hp := ScalarRoot.reconstructed_normal z.property.1 (param_upper z) (branchU_spec z).1
  change a z*qCosine z s+b z*qCoord z s = 2*b z*s ∧
    b z*qCosine z s-a z*qCoord z s = d z s ∧ qCosine z s^2+qCoord z s^2 = 1 at hp
  have h₀ : 0 ≤ (z : ℝ) := by linarith only [z.property.1]
  have h₁ : (z : ℝ) < 1 := by linarith only [param_upper z]
  have hA : (a z)^2 = 1-z := Real.sq_sqrt (sub_nonneg.mpr h₁.le)
  have hB : (b z)^2 = z := Real.sq_sqrt h₀
  have hD : 0 < d z s := by
    apply Real.sqrt_pos.2
    have hu := (branchU_spec z).1
    have hu2 : s^2 ≤ 1/2 := by
      have hi := (sq_le_sq₀ (arg_bounds z).1 (Real.sqrt_nonneg (1/2))).mpr hu.2
      rw [Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)] at hi
      exact hi
    have h := mul_le_mul_of_nonneg_left hu2 h₀
    linarith only [h,param_upper z]
  have hV : 0 < v s := by
    apply Real.sqrt_pos.2
    have h := (branchU_spec z).1.2
    have hu : upper < 1 := by
      have hu2 : upper^2 = 1/2 := Real.sq_sqrt (by norm_num)
      apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
      norm_num [hu2]
    have hs := h.trans_lt hu
    have hm := (sq_lt_sq₀ (arg_bounds z).1 (by norm_num : (0:ℝ) ≤ 1)).mpr hs
    linarith only [hm]
  have hcosΘ : Real.cos (Real.arcsin (legB z)) = a z := by
    rw [Real.cos_arcsin,legB_sq h₀]
    rfl
  have hsinΘ : Real.sin (Real.arcsin (legB z)) = b z :=
    Real.sin_arcsin (by have h : 0 ≤ legB z := Real.sqrt_nonneg _; linarith only [h]) (Real.sqrt_le_one.mpr h₁.le)
  have hX : S28.xForAngle z q =
      2*b z*(a z-b z*(3-4*z)*s)/d z s-4*a z*z := by
    unfold S28.xForAngle
    rw [ht.2.2.1,ht.2.2.2]
    change b z * (2*a z-3*a z*qCosine z s+b z*qCoord z s) /
      (b z*qCosine z s-a z*qCoord z s) = _
    rw [hp.2.1]
    unfold qCosine qCoord
    field_simp [hD.ne']
    linear_combination (-6*b z*b z*s)*hA-(4*a z*d z s)*hB
  constructor
  · change S28.contactEquation z l q = 0
    unfold S28.contactEquation
    rw [ht.1,ht.2.2.1,ht.2.2.2]
    change 2*b z*(-s)+b z*qCoord z s+a z*qCosine z s = 0
    linarith only [hp.1]
  · change S28.s27BalanceEquation z l q = 0
    -- Expand the slot width using the sum rule for cosine.
    have hδ : Real.cos (-Real.arcsin (legB z)-l) = a z*v s+b z*s := by
      rw [Real.cos_sub, Real.cos_neg, Real.sin_neg,hcosΘ,hsinΘ,ht.1,ht.2.1]
      ring
    unfold S28.s27BalanceEquation S28.radius
    change b z * S28.xForAngle z q * Real.cos l + z * Real.sin l +
      a z*b z*(2*Real.cos (-Real.arcsin (legB z)-l)-1) = 0
    rw [hX,ht.1,ht.2.1,hδ]
    have hr := (branchU_spec z).2
    unfold ScalarRoot.residual at hr
    have hm :
        b z * (2*b z*(a z-b z*(3-4*z)*s)/d z s-4*a z*z)*v s +
          z*(-s)+a z*b z*(2*(a z*v s+b z*s)-1) =
          b z*v s*ScalarRoot.residual z s := by
      unfold ScalarRoot.residual
      field_simp [hD.ne',hV.ne']
      linear_combination (s*(d z s)^2*v s)*hB
    rw [hm]
    simp [s,(branchU_spec z).2]

end Bellman.SO2.S27

namespace Bellman.SO2.S27

open Set
open ScalarRoot (a b d v upper)

theorem branchU_at_left (z : Icc (1/4 : ℝ) S28.e27) (hz : (z : ℝ) = 1/4) :
    branchU z = upper := by
  have hb : b (z : ℝ) = 1/2 := by
    rw [hz,ScalarRoot.b,show (1/4:ℝ) = (1/2)^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]
  have hu : upper ∈ ScalarRoot.domain z := by
    constructor
    · rw [hb]
      exact Real.le_sqrt (by norm_num) (by norm_num) |>.2 (by norm_num)
    · rfl
  have hp := branchU_spec z
  apply (ScalarRoot.residual_strictAntiOn z.property.1 (param_upper z)).injOn hp.1 hu
  rw [hp.2,hz,ScalarRoot.at_quarter]

theorem branchU_at_right (z : Icc (1/4 : ℝ) S28.e27) (hz : (z : ℝ) = S28.e27) :
    branchU z = legB z := by
  have hu : b z ∈ ScalarRoot.domain z :=
    ⟨le_rfl,Real.sqrt_le_sqrt (by linarith only [param_upper z])⟩
  have hslot := ScalarRoot.boundary_residual z.property.1 (param_upper z)
  have hp := branchU_spec z
  apply (ScalarRoot.residual_strictAntiOn z.property.1 (param_upper z)).injOn hp.1 hu
  rw [hp.2,hslot,hz,S28.e27_spec.2]

/-- Both angular parameterizations select the same two angles at their common endpoint. -/
theorem branch_matches_s28 (z : Icc (1/4 : ℝ) S28.e27) (w : Icc S28.e27 S29.e28)
    (hz : (z : ℝ) = S28.e27) (hw : (w : ℝ) = S28.e27) :
    branchAngles z = S28.branchAngles w := by
  have hwz := hw.trans hz.symm
  have hs : S28.branchS w = legB w := by
    have h := (S28.branch_left_event w).2 hw
    have hc := S28.e27_e28_subset_parameterBand w.2
    have hb : legB w ∈ Icc (-1 : ℝ) 1 := by
      obtain ⟨hbl,hbu⟩ := (S28.legs_bounds hc).2.2
      exact ⟨by linarith only [hbl],by linarith only [hbu]⟩
    have hr := S28.branchS_spec w
    have hS := S28.sin_firstAngle hc ⟨(S28.collapsedS_pos hc).le.trans hr.1.1,hr.1.2⟩
    change S28.firstAngle (S28.branchS w) = -Real.arcsin (legB w) at h
    rw [h,Real.sin_neg,Real.sin_arcsin hb.1 hb.2] at hS
    linarith only [hS]
  rw [branchAngles,S28.branchAngles,branchU_at_right z hz,hs,hwz, S28.firstAngle,
    S28.secondAngle,Real.arcsin_neg]
  congr 2

end Bellman.SO2.S27

namespace Bellman.SO2.S27

open Set
open ScalarRoot (a b d v upper)

private theorem upper_eq_sin : upper = Real.sin (Real.pi/4) := by
  rw [ScalarRoot.upper,Real.sin_pi_div_four,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1)]
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [show Real.sqrt 2 ≠ 0 by positivity]

theorem branch_angles_at_left (z : Icc (1/4 : ℝ) S28.e27) (hz : (z : ℝ) = 1/4) :
    (branchAngles z).1 = -Real.pi/4 ∧ (branchAngles z).2 = -Real.pi/12 := by
  have hu : upper^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hb : b z = 1/2 := by
    rw [hz,ScalarRoot.b,show (1/4:ℝ) = (1/2)^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]
  have hA : a z = Real.cos (Real.pi/6) := by
    rw [hz,ScalarRoot.a,Real.cos_pi_div_six,show (1-1/4:ℝ)=3/4 by norm_num]
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3)]
    rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hi := upper_eq_sin
  have hcos : Real.cos (Real.pi/4) = upper := by rw [Real.cos_pi_div_four,← Real.sin_pi_div_four,hi]
  constructor
  · change -Real.arcsin (branchU z) = _
    rw [branchU_at_left z hz,hi,Real.arcsin_sin] <;> linarith only [Real.pi_pos]
  · change Real.arcsin (qCoord z (branchU z)) = _
    have h : d z upper = upper := by
      unfold d; rw [hz,hu]; norm_num [upper]
    have hc : qCoord z upper = Real.sin (Real.pi/6-Real.pi/4) := by
      rw [Real.sin_sub,Real.sin_pi_div_six,hcos,← hA,← hi,qCoord,h,hz]
      ring
    rw [branchU_at_left z hz,hc,Real.arcsin_sin] <;> linarith only [Real.pi_pos]

end Bellman.SO2.S27

namespace Bellman.SO2.S27

open Set
open ScalarRoot (a b d v upper)

private theorem branch_angle_constraints_aux (z : Icc (1/4 : ℝ) S28.e27) :
    let θ := Real.arcsin (legB z)
    let l := (branchAngles z).1
    let q := (branchAngles z).2
    (Real.pi/6 ≤ θ ∧ θ ≤ -l ∧ -l ≤ Real.pi/4 ∧ -2*θ-l ≤ q ∧ q < 0) ∧
      ((1/4:ℝ) < z → -2*θ-l < q) := by
  let u := branchU z
  let θ := Real.arcsin (legB z)
  let η := Real.arcsin u
  let p := η-2*θ
  let q := (branchAngles z).2
  have hz : 0 ≤ (z : ℝ) := by linarith only [z.2.1]
  have hz₁ := param_upper z
  have hA : (a z)^2 = 1-z := Real.sq_sqrt (by linarith only [hz₁])
  have hB : (b z)^2 = z := Real.sq_sqrt hz
  have ha : 0 ≤ a z := Real.sqrt_nonneg _
  have hb : 0 ≤ b z := Real.sqrt_nonneg _
  have hu := (arg_bounds z).1
  have hu₂ : u^2 ≤ 1/2 := by
    have h := (sq_le_sq₀ hu (Real.sqrt_nonneg _)).2 (branchU_spec z).1.2
    unfold ScalarRoot.upper at h
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)] at h
    exact h
  have hzU : 0 ≤ (z : ℝ)*u^2 := mul_nonneg hz (sq_nonneg _)
  have hzU' : (z : ℝ)*u^2 ≤ z/2 := by nlinarith only [mul_le_mul_of_nonneg_left hu₂ hz]
  have hD : (d z u)^2 = 1-4*z*u^2 := Real.sq_sqrt (by linarith only [hzU',hz₁])
  have hd : 0 ≤ d z u := Real.sqrt_nonneg _
  have hqSq : (2*(z:ℝ)*u)^2 < (a z*d z u)^2 := by
    have he : (a z*d z u)^2-(2*(z:ℝ)*u)^2 = 1-z-4*z*u^2 := by
      rw [mul_pow,hA,hD]; ring
    linarith only [he,hzU',hz₁]
  have hqNeg : qCoord z u < 0 := sub_neg.mpr ((sq_lt_sq₀ (by positivity) (mul_nonneg ha hd)).mp hqSq)
  have hqn : q < 0 := Real.arcsin_lt_zero.mpr hqNeg
  have hqLow : -(Real.pi/2) ≤ q := Real.neg_pi_div_two_le_arcsin _
  have hAbove : (1/2:ℝ) ≤ b z := by
    apply (sq_le_sq₀ (by norm_num) hb).mp
    linarith only [hB,z.2.1]
  have hUpperEq := upper_eq_sin
  have hθL : Real.pi/6 ≤ θ := by
    rw [← Real.arcsin_sin (show -(Real.pi/2) ≤ Real.pi/6 by linarith [Real.pi_pos])
      (show Real.pi/6 ≤ Real.pi/2 by linarith [Real.pi_pos]),Real.sin_pi_div_six]
    exact Real.arcsin_le_arcsin hAbove
  have hθU : θ ≤ Real.pi/4 := by
    have h := Real.arcsin_le_arcsin (show b z ≤ upper from
      (branchU_spec z).1.1.trans (branchU_spec z).1.2)
    rw [hUpperEq,Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h
    exact h
  have hηU : η ≤ Real.pi/4 := by
    have h := Real.arcsin_le_arcsin (branchU_spec z).1.2
    rw [hUpperEq,Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h
    exact h
  have hηL : 0 ≤ η := Real.arcsin_nonneg.mpr hu
  have hsinθ : Real.sin θ = b z := Real.sin_arcsin (by change -1 ≤ b z; linarith only [hb])
    (Real.sqrt_le_one.mpr (by linarith only [hz₁]))
  have hcosθ : Real.cos θ = a z := by
    dsimp [θ]; rw [Real.cos_arcsin,legB_sq hz]; rfl
  have ht := trig_of_branch z
  have hsinη : Real.sin η = u := by rw [← neg_inj,← Real.sin_neg]; exact ht.1
  have hcosη : Real.cos η = v u := by rw [← Real.cos_neg]; exact ht.2.1
  have hC : Real.cos (p-θ) = v u*(a z*(1-4*z))+u*(b z*(3-4*z)) := by
    change Real.cos (η-2*θ-θ) = _
    rw [show η-2*θ-θ = η-3*θ by ring,Real.cos_sub,Real.cos_three_mul,Real.sin_three_mul,
      hcosη,hsinη,hcosθ,hsinθ]
    linear_combination (4*v u*a z)*hA-(4*u*b z)*hB
  have hR := ScalarRoot.reconstructed_normal z.2.1 hz₁ (branchU_spec z).1
  have hqC : Real.cos (q-θ) = 2*b z*u := by
    rw [Real.cos_sub,hcosθ,hsinθ,ht.2.2.1,ht.2.2.2]
    rw [mul_comm _ (a z),mul_comm _ (b z)]
    exact hR.1
  have hCq : Real.cos (p-θ) ≤ Real.cos (q-θ) := by
    rw [hC,hqC]
    have h1 : v u*(a z*(1-4*z)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos ha (by linarith only [z.2.1]))
    have h2 : u*b z*(3-4*z) ≤ u*b z*2 :=
      mul_le_mul_of_nonneg_left (by linarith only [z.2.1]) (mul_nonneg hu hb)
    nlinarith only [h1,h2]
  have hpq : p ≤ q := by
    apply le_of_not_gt
    intro h
    have hc := Real.strictAntiOn_cos
      (show -(p-θ) ∈ Icc 0 Real.pi from
        ⟨by dsimp [p]; linarith only [hθL,hηU,Real.pi_pos],
          by dsimp [p]; linarith only [hθU,hηL,Real.pi_pos]⟩)
      (show -(q-θ) ∈ Icc 0 Real.pi from
        ⟨by linarith only [hθL,hqn,Real.pi_pos],by linarith only [hθU,hqLow,Real.pi_pos]⟩)
      (show -(p-θ) < -(q-θ) by linarith only [h])
    rw [Real.cos_neg,Real.cos_neg] at hc
    exact (not_lt.mpr hCq) hc
  have hθL' : θ ≤ η := Real.arcsin_le_arcsin (branchU_spec z).1.1
  have h₀ : -2*θ-(-η) ≤ q := by convert hpq using 1 <;> dsimp [p] <;> ring
  change (Real.pi/6 ≤ θ ∧ θ ≤ -(-η) ∧ -(-η) ≤ Real.pi/4 ∧ -2*θ-(-η) ≤ q ∧ q < 0) ∧
    ((1/4:ℝ) < z → -2*θ-(-η) < q)
  rw [neg_neg]
  refine ⟨⟨hθL,hθL',hηU,h₀,hqn⟩,?_⟩
  intro hzStrict
  have hCq' : Real.cos (p-θ) < Real.cos (q-θ) := by
    rw [hC,hqC]
    have h1 : v u*(a z*(1-4*z)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
      (mul_nonpos_of_nonneg_of_nonpos ha (by linarith only [z.2.1]))
    have hb' : 0 < b z := by linarith only [hAbove]
    have hu' : 0 < u := hb'.trans_le (branchU_spec z).1.1
    have h2 : u*b z*(3-4*z) < u*b z*2 :=
      mul_lt_mul_of_pos_left (by linarith only [hzStrict]) (mul_pos hu' hb')
    nlinarith only [h1,h2]
  have he : -2*θ-(-η) = p := by dsimp [p]; ring
  rw [he]
  exact lt_of_le_of_ne hpq (fun h => hCq'.ne (congrArg (fun x => Real.cos (x-θ)) h))

theorem branch_angle_constraints (z : Icc (1/4 : ℝ) S28.e27) :
    let θ := Real.arcsin (legB z)
    let l := (branchAngles z).1
    let q := (branchAngles z).2
    Real.pi/6 ≤ θ ∧ θ ≤ -l ∧ -l ≤ Real.pi/4 ∧ -2*θ-l ≤ q ∧ q < 0 :=
  (branch_angle_constraints_aux z).1

theorem strict_branch_arc (z : Icc (1/4 : ℝ) S28.e27) (h0 : (1/4:ℝ) < z) :
    -2*Real.arcsin (legB z)-(branchAngles z).1 < (branchAngles z).2 :=
  (branch_angle_constraints_aux z).2 h0

theorem strict_branch_entry (z : Icc (1/4 : ℝ) S28.e27) (h1 : (z:ℝ) < S28.e27) :
    -(Real.arcsin (legB z)) < -2*Real.arcsin (legB z)-(branchAngles z).1 := by
  have hu := (branchU_spec z).1
  have hbu : b z < branchU z := lt_of_le_of_ne hu.1 (fun h => by
    have hr := (branchU_spec z).2
    rw [← h] at hr
    exact (ScalarRoot.boundary_residual_pos z.2.1 h1).ne' hr)
  have hb : b z ∈ Icc (-1:ℝ) 1 := ⟨by have h : 0 ≤ b z := Real.sqrt_nonneg _; linarith only [h],
    Real.sqrt_le_one.mpr (by linarith only [param_upper z])⟩
  have hh := arg_bounds z
  have h := Real.strictMonoOn_arcsin hb ⟨by linarith only [hh.1],hh.2⟩ hbu
  change -Real.arcsin (b z) < -2*Real.arcsin (b z)-(-Real.arcsin (branchU z))
  linarith only [h]

theorem arc_angle_order (z : Icc (1/4 : ℝ) S28.e27) :
    -2*Real.arcsin (legB z)-(branchAngles z).1 ≤ (branchAngles z).2 ∧
      (branchAngles z).2 < 0 :=
  (branch_angle_constraints z).2.2.2

end Bellman.SO2.S27
