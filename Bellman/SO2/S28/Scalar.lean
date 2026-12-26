import Bellman.SO2.S28.Endpoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp

/-!
# Scalar form of the S28 contact equations

Set s = -sin p. The first equation gives a*cos q + b*sin q = 2*b*s.
The positive orthogonal component is then sqrt (1 - 4*z*s^2), so q is
determined. The second equation becomes a strictly decreasing function of s.
The atlas sector -arcsin b ≤ p ≤ q < 0 corresponds to a closed interval in s.
-/

open Set

namespace Bellman.SO2.S28

open S29 (D D_pos D_sq Q Q_pos e28 endpointPolynomial e28_spec)

def parameterBand : Set ℝ := Icc (3 / 10) (39 / 100)

/-- The positive value of b*cos q - a*sin q after eliminating q. -/
noncomputable def qDen (z s : ℝ) : ℝ := Real.sqrt (1 - 4 * z * s ^ 2)

noncomputable def pCos (s : ℝ) : ℝ := Real.sqrt (1 - s ^ 2)

noncomputable def qSin (z s : ℝ) : ℝ := 2 * z * s - legA z * qDen z s

noncomputable def qCos (z s : ℝ) : ℝ :=
  legA z * (2 * legB z * s) + legB z * qDen z s

noncomputable def scalarX (z s : ℝ) : ℝ :=
  2 * legB z * (legA z - legB z * (3 - 4 * z) * s) / qDen z s
    - 4 * legA z * z

noncomputable def scalarResidual (z s : ℝ) : ℝ :=
  scalarX z s + (legA z - legB z * s) / pCos s

/-- The value of -sin p where p = q. -/
noncomputable def collapsedS (z : ℝ) : ℝ := legA z / D z

noncomputable def firstAngle (s : ℝ) : ℝ := Real.arcsin (-s)

noncomputable def secondAngle (z s : ℝ) : ℝ := Real.arcsin (qSin z s)

noncomputable def angleSector (z : ℝ) : Set (ℝ × ℝ) :=
  {u | -Real.arcsin (legB z) ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 < 0}

theorem legs_bounds {z : ℝ} (hz : z ∈ parameterBand) :
    39 / 50 ≤ legA z ∧ legA z ≤ 21 / 25 ∧
      27 / 50 ≤ legB z ∧ legB z ≤ 5 / 8 := by
  rcases hz with ⟨hzl, hzu⟩
  have hz₀ : 0 ≤ z := by linarith only [hzl]
  have hz₁ : z ≤ 1 := by linarith only [hzu]
  have ha := legA_sq hz₁
  have hb := legB_sq hz₀
  have hpa : 0 ≤ legA z := Real.sqrt_nonneg _
  have hpb : 0 ≤ legB z := Real.sqrt_nonneg _
  constructor
  · apply (sq_le_sq₀ (by norm_num) hpa).mp
    rw [ha]
    linarith only [hzu]
  constructor
  · apply (sq_le_sq₀ hpa (by norm_num)).mp
    rw [ha]
    linarith only [hzl]
  constructor
  · apply (sq_le_sq₀ (by norm_num) hpb).mp
    rw [hb]
    linarith only [hzl]
  · apply (sq_le_sq₀ hpb (by norm_num)).mp
    rw [hb]
    linarith only [hzu]

theorem qDen_rad_pos {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc 0 (legB z)) :
    0 < 1 - 4 * z * s ^ 2 := by
  have hb := (legs_bounds hz).2.2.2
  have hs2 : s ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := (sq_le_sq₀ hs.1 (by norm_num)).2 (hs.2.trans hb)
  have hprod : 4 * z * s ^ 2 ≤ (4 * (39 / 100) * (5 / 8) ^ 2 : ℝ) := by
    have hpos : 0 ≤ z := by linarith only [hz.1]
    gcongr
    exact hz.2
  linarith only [hprod]

theorem pCos_rad_pos {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc 0 (legB z)) :
    0 < 1 - s ^ 2 := by
  have hs2 : s ^ 2 ≤ (5 / 8 : ℝ) ^ 2 :=
    (sq_le_sq₀ hs.1 (by norm_num)).2 (hs.2.trans (legs_bounds hz).2.2.2)
  linarith only [hs2]

theorem qDen_pos {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc 0 (legB z)) :
    0 < qDen z s := Real.sqrt_pos.2 (qDen_rad_pos hz hs)

theorem pCos_pos {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc 0 (legB z)) :
    0 < pCos s := Real.sqrt_pos.2 (pCos_rad_pos hz hs)

theorem collapsedS_pos {z : ℝ} (hz : z ∈ parameterBand) : 0 < collapsedS z := by
  have ha := legA_pos (by linarith only [hz.2] : z < 1)
  exact div_pos ha (D_pos (by linarith only [hz.1]))

theorem collapsedS_lt_legB {z : ℝ} (hz : z ∈ parameterBand) : collapsedS z < legB z := by
  have hfl : 0 ≤ z := by linarith only [hz.1]
  have hfh : z ≤ 1 := by linarith only [hz.2]
  have hd := D_pos hfl
  have ha : 0 ≤ legA z := Real.sqrt_nonneg _
  have hb : 0 ≤ legB z := Real.sqrt_nonneg _
  apply (div_lt_iff₀ hd).2
  apply (sq_lt_sq₀ ha (mul_nonneg hb hd.le)).1
  rw [mul_pow, D_sq hfl, legA_sq hfh, legB_sq hfl, Q]
  have h : (1 / 4 : ℝ) < z := by linarith only [hz.1]
  nlinarith only [h, mul_pos (sub_pos.mpr h) (show 0 < 8 * z + 4 by positivity)]

/-- Derivative in the eliminated coordinate, valid throughout the whole band. -/
private theorem scalar_hasDerivAt {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc 0 (legB z)) :
    HasDerivAt (scalarResidual z)
      (2 * z * (4 * legA z * legB z * s - (3 - 4 * z)) / qDen z s ^ 3
        + (legA z * s - legB z) / pCos s ^ 3) s := by
  let a := legA z
  let b := legB z
  have hb : b ^ 2 = z := legB_sq (by linarith only [hz.1])
  have hq := qDen_pos hz hs
  have hp := pCos_pos hz hs
  have hq2 : qDen z s ^ 2 = 1 - 4 * z * s^2 := Real.sq_sqrt (qDen_rad_pos hz hs).le
  have hp2 : pCos s ^ 2 = 1 - s^2 := Real.sq_sqrt (pCos_rad_pos hz hs).le
  have hv : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
  have hv2 : HasDerivAt (fun x : ℝ => x^2) (2 * s) s := by
    simpa using hv.pow 2
  have hqd : HasDerivAt (qDen z) ((-(4 * z * (2 * s))) / (2 * qDen z s)) s := by
    simpa [qDen] using (((hv2.const_mul (4 * z)).const_sub 1).sqrt (qDen_rad_pos hz hs).ne')
  have hpd : HasDerivAt pCos (-(2 * s) / (2 * pCos s)) s := by
    simpa [pCos] using ((hv2.const_sub 1).sqrt (pCos_rad_pos hz hs).ne')
  have hn := ((hv.const_mul (b * (3 - 4 * z))).const_sub a).const_mul (2 * b)
  have hm := (hv.const_mul b).const_sub a
  have h := ((hn.div hqd hq.ne').sub_const (4 * a * z)).add (hm.div hpd hp.ne')
  have he₁ :
      ((2 * b * -(b * (3 - 4 * z) * 1)) * qDen z s
          - (2 * b * (a - b * (3 - 4 * z) * s)) * (-(4 * z * (2 * s)) / (2 * qDen z s))) /
          qDen z s ^ 2
        = 2 * z * (4 * a * b * s - (3 - 4 * z)) / qDen z s ^ 3 := by
    field_simp [hq.ne']
    linear_combination
      -4 * b^2 * (3 - 4 * z) * (qDen z s)^3 * hq2
      - 4 * (3 - 4 * z) * (qDen z s)^3 * hb
  have he₂ : (-(b * 1) * pCos s - (a - b * s) * (-(2 * s) / (2 * pCos s))) /
          pCos s ^ 2 = (a * s - b) / pCos s ^ 3 := by
    field_simp [hp.ne']
    linear_combination -2 * b * (pCos s)^3 * hp2
  change HasDerivAt
    (fun x => 2 * b * (a - b * (3 - 4 * z) * x) / qDen z x - 4 * a * z
      + (a - b * x) / pCos x)
    (2 * z * (4 * a * b * s - (3 - 4 * z)) / qDen z s ^ 3
      + (a * s - b) / pCos s ^ 3) s
  simpa only [he₁, he₂] using h

theorem scalar_continuousOn {z : ℝ} (hz : z ∈ parameterBand) :
    ContinuousOn (scalarResidual z) (Icc 0 (legB z)) :=
  fun _ hs => (scalar_hasDerivAt hz hs).continuousAt.continuousWithinAt

theorem scalar_strictAntiOn {z : ℝ} (hz : z ∈ parameterBand) :
    StrictAntiOn (scalarResidual z) (Icc 0 (legB z)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact scalar_continuousOn hz
  · intro s hs
    replace hs : s ∈ Icc 0 (legB z) := interior_subset hs
    rw [(scalar_hasDerivAt hz hs).deriv]
    obtain ⟨ha₀, ha₁, hb₀, _⟩ := legs_bounds hz
    have hz₀ : 0 < z := by linarith only [hz.1]
    have hb : 0 ≤ legB z := by linarith only [hb₀]
    have ha : 0 ≤ legA z := by linarith only [ha₀]
    have hbs : legB z * s ≤ z := by
      calc
        _ ≤ legB z * legB z := mul_le_mul_of_nonneg_left hs.2 hb
        _ = z := by rw [← pow_two, legB_sq hz₀.le]
    have h₁ : 4 * legA z * legB z * s < 3 - 4 * z := by
      calc
        4 * legA z * legB z * s = 4 * legA z * (legB z * s) := by ring
        _ ≤ 4 * (21 / 25 : ℝ) * (39 / 100) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left ha₁ (by norm_num))
            (hbs.trans hz.2) (mul_nonneg hb hs.1) (by norm_num)
        _ < 3 - 4 * z := by linarith only [hz.2]
    have h₂ : legA z * s < legB z := by
      calc
        legA z * s ≤ (21 / 25 : ℝ) * legB z := mul_le_mul ha₁ hs.2 hs.1 (by norm_num)
        _ < legB z := by linarith only [hb₀]
    have hq := qDen_pos hz hs
    have hp := pCos_pos hz hs
    exact add_neg
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h₁)) (by positivity))
      (div_neg_of_neg_of_pos (sub_neg.mpr h₂) (by positivity))

end Bellman.SO2.S28
