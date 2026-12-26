import Bellman.SO2.S28.Branch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Bellman.SO2.S28.ScalarChecks.Part1
import Bellman.SO2.S28.ScalarChecks.Part2
import Bellman.SO2.S28.ScalarChecks.Part3
import Bellman.SO2.S28.ScalarChecks.Part4
import Bellman.SO2.S28.ScalarChecks.Part5
import Bellman.SO2.S28.ScalarChecks.Part6
import Bellman.SO2.S28.ScalarChecks.Part7
import Bellman.SO2.S28.ScalarChecks.Part8
import Bellman.SO2.S28.ScalarChecks.Part9

/-! Verification of the scalar root enclosures and the S28 forest mass gap. -/

namespace Bellman.SO2.S28

open Set
open RationalInterval (Expression)
open RationalInterval.Expression

open scoped Bellman.SO2.S28

@[local simp] private theorem val_const (z s : ℝ) (n : ℕ) :
    (OfNat.ofNat n : Expression).value z s = (n : ℝ) := by
  change ((n : ℚ) : ℝ) = (n : ℝ)
  exact Rat.cast_natCast n

@[local simp] private theorem val_add (z s : ℝ) (x y : Expression) :
    (x+y).value z s = x.value z s + y.value z s := rfl

@[local simp] private theorem val_sub (z s : ℝ) (x y : Expression) :
    (x-y).value z s = x.value z s - y.value z s := rfl

@[local simp] private theorem val_mul (z s : ℝ) (x y : Expression) :
    (x*y).value z s = x.value z s * y.value z s := rfl

@[local simp] private theorem val_div (z s : ℝ) (x y : Expression) :
    (x/y).value z s = x.value z s / y.value z s := rfl

private def consecutive : ℕ → ℕ → List ScalarRow → Bool
  | lo, hi, [] => decide (lo = hi)
  | lo, hi, row :: rows => decide (row.zLow = lo) && consecutive row.zHigh hi rows

private theorem mem_cover {z : ℝ} {lo hi : ℕ} {rows : List ScalarRow}
    (h : consecutive lo hi rows = true) (hl : (lo : ℝ)/20000 ≤ z)
    (hh : z < (hi : ℝ)/20000) :
    ∃ row ∈ rows, row.params.Contains z := by
  induction rows generalizing lo with
  | nil =>
    have he : lo = hi := of_decide_eq_true h
    exact (not_lt_of_ge (he ▸ hl) hh).elim
  | cons row rows ih =>
    obtain ⟨hlo,hrest⟩ := Bool.and_eq_true_iff.mp h
    have he : row.zLow = lo := of_decide_eq_true hlo
    rw [← he] at hl
    by_cases hhi : z ≤ (row.zHigh : ℝ)/20000
    · refine ⟨row, List.mem_cons_self, ?_⟩
      simpa only [RationalInterval.Contains, ScalarRow.params, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using And.intro hl hhi
    · obtain ⟨r, hr, hz⟩ := ih hrest (le_of_lt (lt_of_not_ge hhi))
      exact ⟨r, List.mem_cons_of_mem _ hr, hz⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem scalar_cover : consecutive 6206 7632 scalarRows = true := by decide +kernel

private theorem scalar_checks : scalarRows.all ScalarRow.check = true := by
  simp only [scalarRows, List.all_append, Bool.and_eq_true_iff]
  repeat' apply And.intro
  all_goals first
    | exact scalarRows0_checked
    | exact scalarRows1_checked
    | exact scalarRows2_checked
    | exact scalarRows3_checked
    | exact scalarRows4_checked
    | exact scalarRows5_checked
    | exact scalarRows6_checked
    | exact scalarRows7_checked
    | exact scalarRows8_checked
    | exact scalarRows9_checked
    | exact scalarRows10_checked
    | exact scalarRows11_checked
    | exact scalarRows12_checked
    | exact scalarRows13_checked
    | exact scalarRows14_checked
    | exact scalarRows15_checked
    | exact scalarRows16_checked
    | exact scalarRows17_checked
    | exact scalarRows18_checked
    | exact scalarRows19_checked
    | exact scalarRows20_checked
    | exact scalarRows21_checked
    | exact scalarRows22_checked
    | exact scalarRows23_checked
    | exact scalarRows24_checked
    | exact scalarRows25_checked
    | exact scalarRows26_checked
    | exact scalarRows27_checked
    | exact scalarRows28_checked
    | exact scalarRows29_checked
    | exact scalarRows30_checked
    | exact scalarRows31_checked
    | exact scalarRows32_checked
    | exact scalarRows33_checked
    | exact scalarRows34_checked

private theorem parameter_covered (z : Icc e27 S29.e28) :
    ∃ row ∈ scalarRows, row.params.Contains (z : ℝ) := by
  apply mem_cover scalar_cover
  · norm_num
    exact e27_mem_Ioo.1.le.trans z.2.1
  · norm_num
    have he : S29.e28 < (477 / 125 : ℝ) / 10 := by
      by_contra! h
      have hmono := S29.endpointPolynomial_strictMono.monotoneOn
        (show (477 / 125 : ℝ) / 10 ∈ Ici (3/8) by norm_num)
        (show S29.e28 ∈ Ici (3/8) from S29.e28_spec.1.1) h
      rw [S29.e28_spec.2] at hmono
      norm_num [S29.endpointPolynomial] at hmono
    exact z.2.2.trans_lt (by convert he using 1; norm_num)

private theorem res_value (z s : ℝ) : res.value z s = scalarResidual z s := by
  simp [res, Expression.value, Z, S, A, B, Cp, Dq, scalarResidual, scalarX,
    pCos, qDen, legA, legB, pow_two]

private theorem root_covered (z : Icc e27 S29.e28) {row : ScalarRow}
    (hz : row.params.Contains (z : ℝ)) (hc : row.check = true) :
    row.roots.Contains (branchS z) := by
  let Sr := row.roots
  have hb := e27_e28_subset_parameterBand z.2
  have hroot := branchS_spec z
  have hs : branchS z ∈ Icc 0 (legB z) :=
    ⟨(collapsedS_pos hb).le.trans hroot.1.1, hroot.1.2⟩
  simp only [ScalarRow.check, Bool.and_eq_true_iff] at hc
  have hsLo : (Sr.lo : ℝ) ∈ Icc 0 (legB z) := by
    constructor
    · unfold Sr ScalarRow.roots
      push_cast
      positivity
    · have h := lt_of_checkLo hz (RationalInterval.point_contains Sr.lo) hc.1.1.1.1.1
      exact h.le
  have hsHi : (0 : ℝ) ≤ Sr.hi := by
    unfold Sr ScalarRow.roots
    push_cast
    positivity
  have hresLo := lt_of_checkLo hz (RationalInterval.point_contains Sr.lo) hc.1.1.1.1.2
  have hresHi := lt_of_checkHi hz (RationalInterval.point_contains Sr.hi) hc.1.1.1.2
  rw [res_value, Rat.cast_zero] at hresLo hresHi
  constructor
  · by_contra! h
    have ha := scalar_strictAntiOn hb hs hsLo h
    linarith only [ha, hresLo, hroot.2]
  · by_contra! h
    have ha := scalar_strictAntiOn hb (show (Sr.hi : ℝ) ∈ Icc 0 (legB z) from
      ⟨hsHi,h.le.trans hs.2⟩) hs h
    linarith only [ha,hresHi,hroot.2]

private theorem delta_le_ratio {δ : ℝ} (hl : 0 ≤ δ) (hh : δ < Real.pi) :
    δ ≤ 2 * Real.sin δ / (1 + Real.cos δ) := by
  have ht := Real.le_tan (x := δ/2) (by linarith only [hl]) (by linarith only [hh])
  have hd : 0 < Real.cos (δ/2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [hl, Real.pi_pos], by linarith only [hh]⟩
  have he : (1 + Real.cos δ) = 2 * Real.cos (δ/2)^2 := by
    rw [show δ = 2*(δ/2) by ring, Real.cos_two_mul]
    ring_nf
  have hs : Real.sin δ = 2 * Real.sin (δ/2) * Real.cos (δ/2) := by
    conv_lhs => rw [show δ = 2*(δ/2) by ring, Real.sin_two_mul]
  have hratio : 2 * Real.sin δ / (1+Real.cos δ) = 2 * Real.tan (δ/2) := by
    rw [he, hs, Real.tan_eq_sin_div_cos]
    field_simp [hd.ne']
    ring
  rw [hratio]
  linarith only [ht]

/-- Normalized candidate length before multiplication by the arc radius. -/
noncomputable def candidateMass (z : Icc e27 S29.e28) : ℝ :=
  let p := (branchAngles z).1
  let q := (branchAngles z).2
  (2*legB z*Real.cos p-legB z*Real.cos q-3*legA z*Real.sin q)/legA z + 2*(q-p)

theorem candidate_atlas_length (z : Icc e27 S29.e28) :
    atlasLength z (branchAngles z).1 (branchAngles z).2 =
      (legA z * legB z) * candidateMass z := rfl

private theorem forestMass_value {z s : ℝ} (hz : z ∈ parameterBand) :
    forestMassExpr.value z s = (2*legB z*pCos s-legB z*qCos z s-3*legA z*qSin z s)/legA z := by
  have hz0 : 0 ≤ z := by linarith only [hz.1]
  have hz1 : z < 1 := by linarith only [hz.2]
  have hvalue : forestMassExpr.value z s = (2*legB z*pCos s+(3-4*z)*qDen z s)/legA z-8*z*s := by
    simp [forestMassExpr, Expression.value, Z, S, A, B, Cp, Dq, pCos, qDen, legA, legB, pow_two]
  rw [hvalue]
  have hA := (legA_pos hz1).ne'
  have hA2 := legA_sq hz1.le
  have hB2 := legB_sq hz0
  unfold qCos qSin
  field_simp [hA]
  linear_combination (-3*qDen z s)*hA2 + (qDen z s+2*legA z*s)*hB2

private theorem delta_trig {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc 0 (legB z)) :
    sinDelta.value z s = Real.sin (secondAngle z s-firstAngle s) ∧
    cosDelta.value z s = Real.cos (secondAngle z s-firstAngle s) := by
  rw [Real.sin_sub, Real.cos_sub, sin_firstAngle hz hs, cos_firstAngle,
    sin_secondAngle hz hs, cos_secondAngle hz hs]
  constructor <;>
    simp [sinDelta, cosDelta, Sq, Cq, A, B, Cp, Dq, Z, S, Expression.value, qSin, qCos,
      pCos, qDen, legA, legB, pow_two]
  all_goals ring

private theorem candidateMass_le {z : Icc e27 S29.e28} :
    candidateMass z ≤ massUpper.value (z : ℝ) (branchS z) := by
  have hz := e27_e28_subset_parameterBand z.2
  have hs' := (branchS_spec z).1
  have hs : branchS z ∈ Icc 0 (legB (z : ℝ)) := ⟨(collapsedS_pos hz).le.trans hs'.1, hs'.2⟩
  have hpq := (branchAngles_spec z).1
  let p := (branchAngles z).1
  let q := (branchAngles z).2
  have hd : q-p < Real.pi := by
    have hp := (Real.neg_pi_div_two_le_arcsin (-(branchS z)))
    change -(Real.pi / 2) ≤ p at hp
    have hq : q < 0 := hpq.2.2
    linarith only [hp,hq,Real.pi_pos]
  have hδ := mul_le_mul_of_nonneg_left (delta_le_ratio (sub_nonneg.mpr hpq.2.1) hd)
    (show 0 ≤ (2 : ℝ) by norm_num)
  have htrig := delta_trig hz hs
  change candidateMass z ≤ forestMassExpr.value (z : ℝ) (branchS z) +
    ((2 : ℚ) : ℝ) * (((2 : ℚ) : ℝ) * sinDelta.value (z : ℝ) (branchS z) /
      (((1 : ℚ) : ℝ)+cosDelta.value (z : ℝ) (branchS z)))
  norm_num only [Rat.cast_ofNat, Rat.cast_one]
  rw [forestMass_value hz, htrig.1, htrig.2]
  unfold candidateMass branchAngles
  dsimp only
  rw [cos_firstAngle, cos_secondAngle hz hs, sin_secondAngle hz hs]
  exact add_le_add_left hδ _

private theorem exists_valid_row (z : Icc e27 S29.e28) :
    ∃ row ∈ scalarRows, row.params.Contains (z : ℝ) ∧ row.roots.Contains (branchS z) ∧ row.check = true := by
  obtain ⟨row, hm, hz⟩ := parameter_covered z
  have hc := List.all_eq_true.mp scalar_checks row hm
  exact ⟨row, hm, hz, root_covered z hz hc, hc⟩

/-- Uniform gaps above the normalized candidate length for both competing
forest classes, with all B-prefix norms checked on the enclosing interval. -/
theorem exists_forest_gap (z : Icc e27 S29.e28) :
    ∃ (lo hi : ℚ) (w : ForestWeights),
      (lo : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ (hi : ℝ) ∧ w.check lo hi bOrders = true ∧
      candidateMass z + 1/1000 < (w.mass : ℝ) ∧ candidateMass z + 1/1000 < 2 := by
  obtain ⟨row, _, hz, hs, hc⟩ := exists_valid_row z
  simp only [ScalarRow.check, Bool.and_eq_true_iff] at hc
  have h := lt_of_checkHi hz hs hc.1.1.2
  have hgap := candidateMass_le.trans_lt h
  push_cast at hgap
  refine ⟨row.params.lo, row.params.hi, row.weights, hz.1, hz.2, hc.1.2, ?_, ?_⟩
  · linarith only [hgap, min_le_left (row.weights.mass : ℝ) (2 : ℝ)]
  · linarith only [hgap, min_le_right (row.weights.mass : ℝ) (2 : ℝ)]

/-- The B and C contact orders give a uniform strict margin at the escape
support threshold. The more general statement also allows support error. -/
theorem bc_chain_lower (z : Icc e27 S29.e28)
    {n : ℂ} (hn : ‖n‖ = 1) {K : Set ℂ} {pts : S29.Mark → ℂ}
    (hc : S29.Contacts (legA z) (legB z) K n pts)
    {order : List S29.Mark} (hp : order.Perm S29.cycle)
    (ho : order ∈ bOrders ++ cOrders) {s₀ : ℝ} (h₀ : 0 ≤ s₀)
    (h₁ : s₀ ≤ supportCost (legA z) (legB z) K n)
    (h₂ : s₀ ≤ supportCost (legA z) (legB z) K (-n)) :
    (candidateMass z + 1/1000)*s₀ ≤ chainLength (order.map pts) := by
  have hz := e27_e28_subset_parameterBand z.2
  have hz0 : 0 ≤ (z : ℝ) := by linarith only [hz.1]
  have hz1 : (z : ℝ) ≤ 1 := by linarith only [hz.2]
  obtain ⟨lo,hi,w,hl,hh,hw,hB,hC⟩ := exists_forest_gap z
  rcases List.mem_append.mp ho with hb | hc'
  · exact (mul_le_mul_of_nonneg_right hB.le h₀).trans
      (forest_mass_le_chain hz0 hz1 hn hc hp hb hl hh hw h₁ h₂)
  · exact (mul_le_mul_of_nonneg_right hC.le h₀).trans
      (c_chain_lower hz0 hz1 hn hc hp hc' h₁ h₂)

/-- At the escape support threshold, a B or C contact chain is strictly
longer than the S28 candidate. -/
theorem bc_candidate_lt_chain (z : Icc e27 S29.e28)
    {n : ℂ} (hn : ‖n‖ = 1) {K : Set ℂ} {pts : S29.Mark → ℂ}
    (hc : S29.Contacts (legA z) (legB z) K n pts)
    {order : List S29.Mark} (hp : order.Perm S29.cycle)
    (ho : order ∈ bOrders ++ cOrders)
    (h₁ : legA z * legB z ≤ supportCost (legA z) (legB z) K n)
    (h₂ : legA z * legB z ≤ supportCost (legA z) (legB z) K (-n)) :
    atlasLength z (branchAngles z).1 (branchAngles z).2 < chainLength (order.map pts) := by
  have hz := e27_e28_subset_parameterBand z.2
  have hR : 0 < legA z * legB z :=
    mul_pos (legA_pos (by linarith only [hz.2])) (legB_pos (by linarith only [hz.1]))
  rw [candidate_atlas_length]
  have h := bc_chain_lower z hn hc hp ho hR.le h₁ h₂
  have hgap : 0 < (legA z * legB z)/1000 := div_pos hR (by norm_num)
  nlinarith only [h,hgap]

/-- The S28 candidate has length below one hypotenuse, including at both
events. This separates the collinear competitor from the candidate. -/
theorem candidate_atlas_length_lt_one (z : Icc e27 S29.e28) :
    atlasLength z (branchAngles z).1 (branchAngles z).2 < 1 := by
  have hz := e27_e28_subset_parameterBand z.2
  have hz0 : 0 < (z : ℝ) := by linarith only [hz.1]
  have hz1 : (z : ℝ) < 1 := by linarith only [hz.2]
  have hR := mul_pos (legA_pos hz1) (legB_pos hz0)
  have hR1 : (legA z * legB z)*2 ≤ 1 := by
    have hsq := sq_nonneg (legA z-legB z)
    nlinarith only [hsq, legs_sq hz0.le hz1.le]
  obtain ⟨_,_,_,_,_,_,_,hm⟩ := exists_forest_gap z
  rw [candidate_atlas_length]
  exact (mul_lt_mul_of_pos_left (show candidateMass z < 2 by linarith only [hm]) hR).trans_le hR1

/-- A competitor lying on a single support line and attaining the escape
threshold in its normal direction has length at least one. -/
theorem flat_chain_ge_one (z : Icc e27 S29.e28) {xs : List ℂ} {p₀ n : ℂ}
    (hp : p₀ ∈ xs) (hn : ‖n‖ = 1) (hflat : ∀ p ∈ xs, dot n p = dot n p₀)
    (hs : legA z*legB z ≤ supportCost (legA z) (legB z) {p | p ∈ xs} n) :
    1 ≤ chainLength xs := by
  have hz := e27_e28_subset_parameterBand z.2
  have hz0 : 0 < (z : ℝ) := by linarith only [hz.1]
  have hz1 : (z : ℝ) < 1 := by linarith only [hz.2]
  have ha := legA_pos hz1
  have hb := legB_pos hz0
  have h := S29.supportCost_le_of_zero_width ha.le hb.le (legs_sq hz0.le hz1.le) hp hn hflat
  have h' := hs.trans h
  have h'' : (legA z*legB z)*1 ≤ (legA z*legB z)*chainLength xs := by simpa only [mul_one] using h'
  exact le_of_mul_le_mul_left h'' (mul_pos ha hb)

/-- Inequalities controlling the amount transferred between the two forests,
the initial disk estimate, and the inward directions of the remaining loads. -/
theorem transfer_margins (z : Icc e27 S29.e28) :
    let a := legA z
    let b := legB z
    let p := (branchAngles z).1
    let q := (branchAngles z).2
    let δ := q-p
    let u := (q+Real.arcsin b)/2
    let Λ := (2*b*Real.cos p-b*Real.cos q-3*a*Real.sin q)/a
    a*δ < -Real.sin q ∧
    -4*Real.sin q < Λ ∧
    4*Real.sin u < 1 ∧
    (a+b)*δ < 2*min (b*Real.cos δ-a*Real.sin δ) (a*Real.cos δ-b*Real.sin δ) ∧
    a*δ*Real.sin u < Real.cos (u-p) := by
  dsimp only
  let x : ℝ := z
  let s := branchS z
  let a := legA x
  let b := legB x
  let p := (branchAngles z).1
  let q := (branchAngles z).2
  let δ := q-p
  let u := (q+Real.arcsin b)/2
  let dt := deltaUpper.value x s
  let Λ := (2*b*Real.cos p-b*Real.cos q-3*a*Real.sin q)/a
  change a*δ < -Real.sin q ∧ -4*Real.sin q < Λ ∧ 4*Real.sin u < 1 ∧
    (a+b)*δ < 2*min (b*Real.cos δ-a*Real.sin δ) (a*Real.cos δ-b*Real.sin δ) ∧
    a*δ*Real.sin u < Real.cos (u-p)
  obtain ⟨row, _, hZ, hS, hrow⟩ := exists_valid_row z
  simp only [ScalarRow.check, Bool.and_eq_true_iff] at hrow
  have hz := e27_e28_subset_parameterBand z.2
  have hz0 : 0 ≤ x := by linarith only [hz.1]
  have hb1 : b ≤ 1 := by
    have hh : b ≤ 5/8 := (legs_bounds hz).2.2.2
    linarith only [hh]
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hs' := (branchS_spec z).1
  have hs : s ∈ Icc 0 b := ⟨(collapsedS_pos hz).le.trans hs'.1, hs'.2⟩
  have hpq := (branchAngles_spec z).1
  have hp : -Real.arcsin b ≤ p := hpq.1
  have hpq' : p ≤ q := hpq.2.1
  have hq : q < 0 := hpq.2.2
  have htheta := Real.arcsin_le_pi_div_two b
  have hqθ : q+Real.arcsin b ∈ Icc 0 Real.pi :=
    ⟨by linarith only [hp,hpq'], by linarith only [hq,htheta,Real.pi_pos]⟩
  have hu : 0 ≤ Real.sin u := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · dsimp [u]; linarith only [hqθ.1]
    · dsimp [u]; linarith only [hqθ.2, Real.pi_pos]
  have htrig : sinDelta.value x s = Real.sin δ ∧ cosDelta.value x s = Real.cos δ :=
    delta_trig hz hs
  have hdt : dt = 2*Real.sin δ/(1+Real.cos δ) := by
    show ((2 : ℚ) : ℝ)*sinDelta.value x s/(((1 : ℚ) : ℝ)+cosDelta.value x s) = _
    rw [htrig.1,htrig.2]
    norm_num only [Rat.cast_one, Rat.cast_ofNat]
  have hδ : δ ≤ dt := by
    rw [hdt]
    apply delta_le_ratio (sub_nonneg.mpr hpq')
    linarith only [hp,hq,htheta,Real.pi_pos]
  have hsin : Sq.value x s = Real.sin q := by
    rw [show q = secondAngle x s from rfl, sin_secondAngle (z := x) (s := s) hz hs]
    simp [Sq, A, Dq, Z, S, Expression.value, qSin, qDen, legA, pow_two]
  have hcos : Cq.value x s = Real.cos q := by
    rw [show q = secondAngle x s from rfl, cos_secondAngle (z := x) (s := s) hz hs]
    simp [Cq, A, B, Dq, Z, S, Expression.value, qCos, qDen, legA, legB, pow_two]
  have hcp : Cp.value x s = Real.cos p := by
    rw [show p = firstAngle s from rfl, cos_firstAngle]
    simp [Cp, S, Expression.value, pCos, pow_two]
  have hsp : Real.sin p = -s := sin_firstAngle hz hs
  have hforest : forestMassExpr.value x s = Λ := by
    rw [forestMass_value hz]
    unfold Λ
    rw [show p = firstAngle s from rfl, show q = secondAngle x s from rfl,
      cos_firstAngle, cos_secondAngle hz hs, sin_secondAngle hz hs]
  have hA_val : A.value x s = a := by simp [A, Z, Expression.value, a, legA]
  have hB_val : B.value x s = b := rfl
  have habcos : cosQTheta.value x s = Real.cos (q+Real.arcsin b) := by
    have hh₁ : Real.cos (Real.arcsin b) = a := by
      rw [Real.cos_arcsin, show b^2 = x from legB_sq hz0]
      rfl
    have hh₂ := Real.sin_arcsin (show -1 ≤ b by linarith only [hb]) hb1
    simp only [cosQTheta, val_sub, val_mul, hsin, hcos, hA_val, hB_val]
    rw [Real.cos_add, hh₁, hh₂]
    change a*Real.cos q-b*Real.sin q = Real.cos q*a-Real.sin q*b
    ring
  have hsh : sinHalf.value x s = Real.sin u := by
    change Real.sqrt ((((1 : ℚ) : ℝ)-cosQTheta.value x s)/((2 : ℚ) : ℝ)) = _
    rw [habcos]
    norm_num only [Rat.cast_one, Rat.cast_ofNat]
    exact (Real.sin_half_eq_sqrt hqθ.1 (by linarith only [hqθ.2,Real.pi_pos])).symm
  have hch : cosHalf.value x s = Real.cos u := by
    change Real.sqrt ((((1 : ℚ) : ℝ)+cosQTheta.value x s)/((2 : ℚ) : ℝ)) = _
    rw [habcos]
    norm_num only [Rat.cast_one, Rat.cast_ofNat]
    exact (Real.cos_half (by linarith only [hqθ.1,Real.pi_pos]) hqθ.2).symm
  have checked (e : Expression) (h : e ∈ margins) : 0 < e.value x s := by
    have hr := lt_of_checkLo hZ hS (List.all_eq_true.mp hrow.2 e h)
    simpa using hr
  have h₁ := checked (0-Sq-A*deltaUpper) (by simp only [margins, List.mem_cons, true_or])
  have h₂ := checked (forestMassExpr+4*Sq) (by simp only [margins, List.mem_cons, true_or, or_true])
  have h₃ := checked (1-4*sinHalf) (by simp only [margins, List.mem_cons, true_or, or_true])
  have h₄ := checked (2*(B*cosDelta-A*sinDelta)-(A+B)*deltaUpper)
    (by simp only [margins, List.mem_cons, true_or, or_true])
  have h₅ := checked (2*(A*cosDelta-B*sinDelta)-(A+B)*deltaUpper)
    (by simp only [margins, List.mem_cons, true_or, or_true])
  have h₆ := checked (cosHalf*Cp-sinHalf*S-A*deltaUpper*sinHalf)
    (by simp only [margins, List.mem_cons, true_or, or_true])
  have n0 : (0 : Expression).value x s = 0 := by norm_num [OfNat.ofNat, Expression.value]
  have n1 : (1 : Expression).value x s = 1 := by norm_num [OfNat.ofNat, Expression.value]
  have n2 : (2 : Expression).value x s = 2 := by norm_num [OfNat.ofNat, Expression.value]
  have n4 : (4 : Expression).value x s = 4 := by norm_num [OfNat.ofNat, Expression.value]
  have hdd : deltaUpper.value x s = dt := rfl
  have hS_val : S.value x s = s := rfl
  simp only [val_add, val_sub, val_mul, n0, n1, n2, n4, hA_val, hB_val,
    hS_val, hdd, htrig.1, htrig.2, hsin, hforest, hsh, hch, hcp] at h₁ h₂ h₃ h₄ h₅ h₆
  have hcos_sub : Real.cos (u-p) = Real.cos u*Real.cos p-Real.sin u*s := by
    rw [Real.cos_sub, hsp]
    ring
  refine ⟨?_, by linarith only [h₂], by linarith only [h₃], ?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_left hδ ha
    linarith only [h₁,hm]
  · have hm := mul_le_mul_of_nonneg_left hδ (add_nonneg ha hb)
    rcases le_total (b*Real.cos δ-a*Real.sin δ) (a*Real.cos δ-b*Real.sin δ) with ht | ht
    · rw [min_eq_left ht]
      linarith only [h₄,hm]
    · rw [min_eq_right ht]
      linarith only [h₅,hm]
  · have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ ha) hu
    linarith only [h₆,hm,hcos_sub]

end Bellman.SO2.S28
