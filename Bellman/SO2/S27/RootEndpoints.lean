import Bellman.SO2.S27.ScalarRoot
import Bellman.SO2.S28.SlotEvent
import Bellman.SO2.GridInterval
import Bellman.SO2.S28.ScalarChecker

/-! Endpoint signs for the monotone S27 root problem. The two derivative
signs are checked over the whole rational parameter band. -/

namespace Bellman.SO2.S27.ScalarRoot

open Set
open RationalInterval (Expression)
open RationalInterval.Expression

open scoped Bellman.SO2.S28

private def X : Expression := .parameter
private def Al : Expression := (1-X).sqrt
private def Bl : Expression := X.sqrt
private def Dr : Expression := (1-2*X).sqrt
private def Dl : Expression := (1-4*X*X).sqrt
private def U : Expression := (1/2 : Expression).sqrt
private def Hl : Expression := Al-X*(3-4*X)
private def Hr : Expression := Al-Bl*(3-4*X)*U

private def leftDerivExpr : Expression :=
  Hl/(Bl*Dl)+2*Bl*(0-1/(2*Al)-3+8*X)/Dl+8*Bl*X*Hl/(Dl*Dl*Dl)-
    4*Al+(2*X-1)/Al-X/(2*(Al*Al*Al))

private def rightDerivExpr : Expression :=
  Hr/(Bl*Dr)+2*Bl*(0-1/(2*Al)+U*(12*X-3)/(2*Bl))/Dr+2*Bl*Hr/(Dr*Dr*Dr)-
    4*Al+2*X/Al-2+(U-Bl)/Al+(2*Al-1)/(2*Bl)

private def box (i : ℕ) : RationalInterval := ⟨(i : ℚ)/1000, ((i : ℚ)+1)/1000⟩

private def endpointGrid : List ℕ := (List.range 71).map (250+·)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem endpoint_checks : endpointGrid.all (fun i =>
    leftDerivExpr.gridHi (box i) (RationalInterval.point 0) 0 &&
    rightDerivExpr.gridHi (box i) (RationalInterval.point 0) 0) = true := by decide +kernel

private theorem covered {z : ℝ} (hz : z ∈ Icc (1/4 : ℝ) (8/25)) :
    ∃ i ∈ endpointGrid, (box i).Contains z := by
  have h0 : 0 ≤ z*1000 := by linarith only [hz.1]
  let i := ⌊z*1000⌋₊
  have hi1 : (i : ℝ) ≤ z*1000 := Nat.floor_le h0
  have hi2 : z*1000 < (i : ℝ)+1 := Nat.lt_floor_add_one _
  have hil : 250 ≤ i := by
    apply (Nat.le_floor_iff h0).2
    norm_num
    linarith only [hz.1]
  have hiu : i ≤ 320 := by
    have hh : (i : ℝ) ≤ 320 := by linarith only [hi1,hz.2]
    exact_mod_cast hh
  refine ⟨i, ?_, ?_⟩
  · apply List.mem_map.mpr
    exact ⟨i-250,List.mem_range.mpr (by omega),by omega⟩
  · unfold box RationalInterval.Contains
    push_cast
    constructor <;> linarith only [hi1,hi2]

private theorem leftDeriv {z : ℝ} (hz : z ∈ Icc (1/4 : ℝ) (8/25)) :
    HasDerivAt S28.slotResidual (leftDerivExpr.value z 0) z := by
  have h₀ : 0 < z := by linarith only [hz.1]
  have h₁ : z < 1 := by linarith only [hz.2]
  have hd : 0 < 1-4*z^2 := by
    have h := (sq_le_sq₀ h₀.le (by norm_num : (0:ℝ) ≤ 8/25)).mpr hz.2
    linarith only [h]
  convert S28.slot_hasDerivAt_of_rad_pos h₀ h₁ hd using 1
  simp [leftDerivExpr,Expression.value,Hl,X,Al,Bl,Dl,S28.slotNumerator,S28.slotDen,legA,legB,pow_succ,pow_two]
  ring_nf

private noncomputable def denRight (z : ℝ) := Real.sqrt (1-2*z)

private noncomputable def numRight (z : ℝ) := a z-b z*(3-4*z)*upper

private theorem rightDeriv {z : ℝ} (hz : z ∈ Icc (1/4 : ℝ) (8/25)) :
    HasDerivAt (fun z => residual z upper) (rightDerivExpr.value z 0) z := by
  have hu : upper ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hu0 : 0 < upper := Real.sqrt_pos.2 (by norm_num)
  have hv : v upper = upper := by unfold v; rw [hu]; norm_num [upper]
  have hdEq (w : ℝ) : d w upper = denRight w := by
    unfold d denRight
    rw [hu, show 4*w*(1/2) = 2*w by ring]
  have h₀ : 0 < z := by linarith only [hz.1]
  have h₁ : 0 < 1-z := by linarith only [hz.2]
  have h₂ : 0 < 1-2*z := by linarith only [hz.2]
  have ha : 0 < a z := Real.sqrt_pos.2 h₁
  have hb : 0 < b z := Real.sqrt_pos.2 h₀
  have hd : 0 < denRight z := Real.sqrt_pos.2 h₂
  have hi : HasDerivAt (fun w : ℝ => w) 1 z := hasDerivAt_id z
  have ha' : HasDerivAt a (-1/(2*a z)) z := by
    simpa [a] using (hi.const_sub 1).sqrt h₁.ne'
  have hb' : HasDerivAt b (1/(2*b z)) z := by
    simpa [b] using hi.sqrt h₀.ne'
  have hd' : HasDerivAt denRight (-2/(2*denRight z)) z := by
    simpa [denRight] using ((hi.const_mul 2).const_sub 1).sqrt h₂.ne'
  have hB : (b z)^2 = z := Real.sq_sqrt h₀.le
  have hN : HasDerivAt numRight (-1/(2*a z) + upper*(12*z-3)/(2*b z)) z := by
    convert ha'.sub ((hb'.mul ((hi.const_mul 4).const_sub 3)).mul_const upper) using 1
    field_simp [ha.ne',hb.ne']
    linear_combination -16 * a z * upper * hB
  have hFirst := ((hb'.const_mul 2).mul hN).div hd' hd.ne'
  have hSecond := (ha'.const_mul 4).mul hi
  have hThird := (ha'.pow 2).const_mul 2
  have hFourth :
      HasDerivAt (fun w => ((2*a w-1)*b w*upper-a w)/upper)
        ((upper-b z)/a z+(2*a z-1)/(2*b z)) z := by
    convert (((((ha'.const_mul 2).sub_const 1).mul hb').mul_const upper).sub ha').div_const upper using 1
    field_simp [ha.ne',hb.ne',hu0.ne']
    linear_combination 16 * (b z)^2 * (a z)^2 * hu
  have h := ((hFirst.sub hSecond).add hThird).add hFourth
  convert h using 1
  · funext w
    simp only [residual,hdEq,hv,numRight]
  · have eqV : U.value z 0 = upper := by norm_num [U,Expression.value,upper]
    simp only [rightDerivExpr,Hr,Expression.value,X,Al,Bl,Dr,numRight]
    norm_num only [Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
    rw [eqV]
    simp only [show Real.sqrt (1-z) = a z from rfl, show Real.sqrt z = b z from rfl,
      show Real.sqrt (1-2*z) = denRight z from rfl]
    field_simp [ha.ne',hb.ne',hd.ne'] <;> ring

private theorem leftAnti : StrictAntiOn S28.slotResidual (Icc (1/4 : ℝ) (8/25)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun z hz => (leftDeriv hz).continuousAt.continuousWithinAt
  intro z hz
  have hz' := interior_subset hz
  rw [(leftDeriv hz').deriv]
  obtain ⟨i,hi,hbox⟩ := covered hz'
  have hc := Bool.and_eq_true_iff.mp (List.all_eq_true.mp endpoint_checks i hi)
  simpa only [Rat.cast_zero] using lt_of_gridHi hbox (RationalInterval.point_contains 0) hc.1

private theorem rightAnti :
    StrictAntiOn (fun z => residual z upper) (Icc (1/4 : ℝ) (8/25)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun z hz => (rightDeriv hz).continuousAt.continuousWithinAt
  intro z hz
  have hz' := interior_subset hz
  rw [(rightDeriv hz').deriv]
  obtain ⟨i,hi,hbox⟩ := covered hz'
  have hc := Bool.and_eq_true_iff.mp (List.all_eq_true.mp endpoint_checks i hi)
  simpa only [Rat.cast_zero] using lt_of_gridHi hbox (RationalInterval.point_contains 0) hc.2

theorem boundary_residual {z : ℝ} (h0 : (1/4:ℝ) ≤ z) (h1 : z ≤ 8/25) :
    residual z (b z) = S28.slotResidual z := by
  rw [at_slot_event h0 h1]
  have ha : a z ≠ 0 := (Real.sqrt_pos.2 (by linarith only [h1])).ne'
  rw [sub_div,div_self ha]
  unfold S28.slotResidual S28.slotNumerator S28.slotDen
  change 2*b z*(a z-z*(3-4*z))/Real.sqrt (1-4*z^2)-4*a z*z+(1-z/a z) =
    2*b z*(a z-z*(3-4*z))/Real.sqrt (1-4*z^2)-4*a z*z+1-z/a z
  ring

theorem boundary_residual_pos {z : ℝ} (h0 : (1/4:ℝ) ≤ z) (h1 : z < S28.e27) :
    0 < residual z (b z) := by
  have he : S28.e27 ∈ Icc (1/4 : ℝ) (8/25) :=
    ⟨by linarith only [S28.e27_mem_Ioo.1],by linarith only [S28.e27_mem_Ioo.2]⟩
  have hz : z ∈ Icc (1/4 : ℝ) (8/25) := ⟨h0,h1.le.trans he.2⟩
  rw [boundary_residual h0 hz.2,← S28.e27_spec.2]
  exact leftAnti hz he h1

theorem branch_existsUnique {z : ℝ} (hz : z ∈ Icc (1/4 : ℝ) S28.e27) :
    ∃! u : ℝ, u ∈ domain z ∧ residual z u = 0 := by
  have he : S28.e27 ∈ Icc (1/4 : ℝ) (8/25) :=
    ⟨by linarith only [S28.e27_mem_Ioo.1], by linarith only [S28.e27_mem_Ioo.2]⟩
  have hz' : z ∈ Icc (1/4 : ℝ) (8/25) := ⟨hz.1,hz.2.trans he.2⟩
  refine existsUnique_root hz'.1 hz'.2 ?_ ?_
  · rw [boundary_residual hz'.1 hz'.2,← S28.e27_spec.2]
    exact leftAnti.antitoneOn hz' he hz.2
  · have h := rightAnti.antitoneOn (show (1/4 : ℝ) ∈ Icc (1/4 : ℝ) (8/25) by norm_num) hz' hz.1
    rwa [at_quarter] at h

end Bellman.SO2.S27.ScalarRoot
