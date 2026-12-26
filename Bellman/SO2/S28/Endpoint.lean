import Bellman.SO2.S29.Solution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.LinearCombination

/-!
# The collapsed-arc equations at the S28/S29 interface

The S28 contact equations at p = q give the same exact cubic as S29.
On the angle sector (-π/2, 0) the collapsed angle is unique.
-/

open scoped ENNReal
open Set

namespace Bellman.SO2.S28

open S29 (D D_pos D_sq Q Q_pos e28 endpointPolynomial e28_spec)

/-- The horizontal endpoint coordinate in the atlas. -/
noncomputable def xForAngle (z q : ℝ) : ℝ :=
  legB z * (2 * legA z - 3 * legA z * Real.cos q + legB z * Real.sin q) /
    (legB z * Real.cos q - legA z * Real.sin q)

noncomputable def contactEquation (z p q : ℝ) : ℝ :=
  2 * legB z * Real.sin p + legB z * Real.sin q + legA z * Real.cos q

noncomputable def balanceEquation (z p q : ℝ) : ℝ :=
  legB z * xForAngle z q * Real.cos p + z * Real.sin p + legA z * legB z

noncomputable def residual (z : ℝ) (pq : ℝ × ℝ) : ℝ × ℝ :=
  (contactEquation z pq.1 pq.2, balanceEquation z pq.1 pq.2)

noncomputable def atlasLength (z p q : ℝ) : ℝ :=
  legA z * legB z *
    ((2 * legB z * Real.cos p - legB z * Real.cos q - 3 * legA z * Real.sin q) / legA z
      + 2 * (q - p))

noncomputable def collapsedAngle (z : ℝ) : ℝ :=
  -Real.arctan (legA z / (3 * legB z))

theorem angle_denominator_pos {z q : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hq : q ∈ Ioo (-(Real.pi / 2)) 0) :
    0 < legB z * Real.cos q - legA z * Real.sin q := by
  have hpos : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hc := Real.cos_pos_of_mem_Ioo ⟨hq.1, hq.2.trans hpos⟩
  have hsin : Real.sin q < 0 := by
    have h : 0 < -q := neg_pos.mpr hq.2
    have hf : -q < Real.pi := by linarith [hq.1, Real.pi_pos]
    have hs := Real.sin_pos_of_pos_of_lt_pi h hf
    rwa [Real.sin_neg, neg_pos] at hs
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg (legA_pos hz1) hsin).trans
    (mul_pos (legB_pos hz0) hc))

theorem collapsedAngle_mem {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    collapsedAngle z ∈ Ioo (-(Real.pi / 2)) 0 := by
  unfold collapsedAngle
  have hx : 0 < legA z / (3 * legB z) := div_pos (legA_pos hz1) (by have := legB_pos hz0; positivity)
  have hp := Real.arctan_lt_arctan hx
  rw [Real.arctan_zero] at hp
  exact ⟨neg_lt_neg (Real.arctan_lt_pi_div_two _), neg_neg_of_pos hp⟩

theorem collapsedAngle_values {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Real.cos (collapsedAngle z) = 3 * legB z / D z ∧
      Real.sin (collapsedAngle z) = -legA z / D z := by
  let a := legA z
  let b := legB z
  have hb : 0 < b := legB_pos hz0
  have hd : 0 < D z := D_pos hz0.le
  have hbsq : b^2 = z := legB_sq hz0.le
  have hasq : a^2 = 1-z := legA_sq hz1.le
  have hD : D z ^ 2 = Q z := D_sq hz0.le
  have hs : Real.sqrt (1 + (a / (3 * b)) ^ 2) = D z / (3 * b) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), div_pow, div_pow, hD]
    apply (eq_div_iff (pow_ne_zero _ (show 3 * b ≠ 0 by positivity))).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ (show 3 * b ≠ 0 by positivity))]
    rw [mul_pow, hasq, hbsq]
    unfold Q
    ring
  change Real.cos (-Real.arctan (a / (3 * b))) = 3 * b / D z ∧
    Real.sin (-Real.arctan (a / (3 * b))) = -a / D z
  rw [Real.cos_neg, Real.cos_arctan, Real.sin_neg, Real.sin_arctan, hs]
  constructor <;> field_simp [hb.ne', hd.ne']

theorem contact_of_collapsedAngle {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    contactEquation z (collapsedAngle z) (collapsedAngle z) = 0 := by
  obtain ⟨hc, hs⟩ := collapsedAngle_values hz0 hz1
  rw [contactEquation, hc, hs]
  ring

theorem eq_collapsedAngle_of_contact {z p : ℝ} (hz0 : 0 < z)
    (hp : p ∈ Ioo (-(Real.pi / 2)) 0) (h : contactEquation z p p = 0) :
    p = collapsedAngle z := by
  have hb : 0 < legB z := legB_pos hz0
  have hp' : p < Real.pi / 2 := hp.2.trans (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos p := Real.cos_pos_of_mem_Ioo ⟨hp.1, hp'⟩
  have htan : Real.tan p = -(legA z / (3 * legB z)) := by
    rw [Real.tan_eq_sin_div_cos, ← neg_div]
    apply (div_eq_div_iff hc.ne' (by positivity : 3 * legB z ≠ 0)).mpr
    unfold contactEquation at h
    linarith only [h]
  rw [collapsedAngle, ← Real.arctan_neg, ← htan, Real.arctan_tan hp.1 hp']

theorem xForAngle_collapsed {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    xForAngle z (collapsedAngle z) =
      2 * legA z * legB z * (D z - 5 * legB z) / (1 + 2 * z) := by
  obtain ⟨hc, hs⟩ := collapsedAngle_values hz0 hz1
  have hd := D_pos hz0.le
  rw [xForAngle, hc, hs]
  have hb : legB z ^ 2 = z := legB_sq hz0.le
  have ha : legA z ^ 2 = 1 - z := legA_sq hz1.le
  have hden : legB z * (3 * legB z / D z) - legA z * (-legA z / D z) =
      (1 + 2 * z) / D z := by
    field_simp [hd.ne']
    linarith only [hb, ha]
  rw [hden]
  field_simp [hd.ne', show 1 + 2 * z ≠ 0 by positivity]
  ring

theorem balance_of_collapsedAngle {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    balanceEquation z (collapsedAngle z) (collapsedAngle z) =
      (legA z * legB z / ((1 + 2 * z) * D z)) * (Q z * D z - legB z * (1 + 32 * z)) := by
  obtain ⟨hc, hs⟩ := collapsedAngle_values hz0 hz1
  rw [balanceEquation, xForAngle_collapsed hz0 hz1, hc, hs]
  rw [show z * (-legA z / D z) = legB z^2 * (-legA z / D z) by rw [legB_sq hz0.le]]
  calc
    _ = (legA z * legB z / ((1 + 2 * z) * D z)) *
        (6 * legB z^2 * (D z - 5 * legB z) - legB z * (1 + 2 * z) + (1 + 2 * z) * D z) := by
      field_simp [(D_pos hz0.le).ne', show 1 + 2 * z ≠ 0 by positivity]
      ring
    _ = _ := by rw [legB_sq hz0.le]; unfold Q; ring

theorem squared_endpoint_gap {z : ℝ} (hz : 0 ≤ z) :
    (legB z * (1 + 32 * z)) ^ 2 - (Q z * D z) ^ 2 = endpointPolynomial z := by
  rw [mul_pow, mul_pow, legB_sq hz, D_sq hz]
  unfold Q endpointPolynomial
  ring

theorem balance_zero_iff_endpointPolynomial {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    balanceEquation z (collapsedAngle z) (collapsedAngle z) = 0 ↔ endpointPolynomial z = 0 := by
  have ha := legA_pos hz1
  have hb := legB_pos hz0
  have hd := D_pos hz0.le
  have hQ := Q_pos hz0.le
  have hmul : legA z * legB z / ((1 + 2 * z) * D z) ≠ 0 := by positivity
  rw [balance_of_collapsedAngle hz0 hz1, mul_eq_zero, or_iff_right hmul,
    ← squared_endpoint_gap hz0.le, sub_eq_zero, sub_eq_zero,
    sq_eq_sq₀ (by positivity) (by positivity), eq_comm]

theorem collapsed_equations_iff {z p : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hp : p ∈ Ioo (-(Real.pi / 2)) 0) :
    residual z (p,p) = 0 ↔ endpointPolynomial z = 0 ∧ p = collapsedAngle z := by
  constructor
  · intro h
    have h₁ : contactEquation z p p = 0 := congrArg Prod.fst h
    have h₂ : balanceEquation z p p = 0 := congrArg Prod.snd h
    have he := eq_collapsedAngle_of_contact hz0 hp h₁
    rw [he] at h₂
    exact ⟨(balance_zero_iff_endpointPolynomial hz0 hz1).mp h₂, he⟩
  · rintro ⟨h, rfl⟩
    change (contactEquation z _ _, balanceEquation z _ _) = (0, 0)
    rw [contact_of_collapsedAngle hz0 hz1, (balance_zero_iff_endpointPolynomial hz0 hz1).mpr h]

theorem atlasLength_collapsed {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    atlasLength z (collapsedAngle z) (collapsedAngle z) = 3 * legB z / D z := by
  obtain ⟨hc, hs⟩ := collapsedAngle_values hz0 hz1
  rw [atlasLength, hc, hs, sub_self, mul_zero, add_zero]
  calc
    _ = (3 * legB z / D z) * (legA z^2 + legB z^2) := by
      field_simp [(legA_pos hz1).ne', (D_pos hz0.le).ne']
      ring
    _ = _ := by rw [legs_sq hz0.le hz1.le, mul_one]

theorem endpoint_angle_existsUnique :
    ∃! p : ℝ, p ∈ Ioo (-(Real.pi / 2)) 0 ∧ residual e28 (p,p) = 0 := by
  have hz0 : 0 < e28 := by linarith only [e28_spec.1.1]
  have hz1 : e28 < 1 := by linarith only [e28_spec.1.2]
  have hp := collapsedAngle_mem hz0 hz1
  exact ⟨collapsedAngle e28, ⟨hp, (collapsed_equations_iff hz0 hz1 hp).mpr ⟨e28_spec.2, rfl⟩⟩,
    fun p h => ((collapsed_equations_iff hz0 hz1 h.1).mp h.2).2⟩

/-- At the collapsed S28 endpoint the atlas's length formula agrees with the proved optimum. -/
theorem endpoint_formula_eq_optimum {p : ℝ} (hp : p ∈ Ioo (-(Real.pi / 2)) 0)
    (h : residual e28 (p,p) = 0) :
    ENNReal.ofReal (atlasLength e28 p p) = optimum e28 := by
  have hz0 : 0 < e28 := by linarith only [e28_spec.1.1]
  have hz1 : e28 ≤ 1/2 := by linarith only [e28_spec.1.2]
  have hz' : e28 < 1 := by linarith only [hz1]
  rw [((collapsed_equations_iff hz0 hz' hp).mp h).2, atlasLength_collapsed hz0 hz',
    S29.exact le_rfl hz1]
  rfl

end Bellman.SO2.S28
