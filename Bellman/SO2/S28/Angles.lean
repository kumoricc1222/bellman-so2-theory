import Bellman.SO2.S28.Scalar

/-! The scalar coordinate and the atlas angle equations are equivalent on the entire S28 sector. -/

open Set

namespace Bellman.SO2.S28

open S29 (D D_pos D_sq Q endpointPolynomial e28 e28_spec)

theorem pCos_legB {z : ℝ} (hz : 0 ≤ z) : pCos (legB z) = legA z := by
  rw [pCos, legB_sq hz, legA]

theorem firstAngle_mem {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc (collapsedS z) (legB z)) :
    firstAngle s ∈ Ioo (-(Real.pi / 2)) 0 := by
  have hsl := (collapsedS_pos hz).trans_le hs.1
  have hsh : s < 1 := by linarith only [hs.2, (legs_bounds hz).2.2.2]
  constructor
  · exact Real.neg_pi_div_two_lt_arcsin.2 (by linarith only [hsh])
  · exact Real.arcsin_lt_zero.2 (neg_neg_of_pos hsl)

theorem sin_firstAngle {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc 0 (legB z)) :
    Real.sin (firstAngle s) = -s := by
  simpa only [firstAngle] using Real.sin_arcsin
    (show -1 ≤ -s by linarith only [hs.2, (legs_bounds hz).2.2.2])
    (show -s ≤ 1 by linarith only [hs.1])

theorem cos_firstAngle (s : ℝ) : Real.cos (firstAngle s) = pCos s := by
  rw [firstAngle, Real.cos_arcsin, neg_pow_two, pCos]

private theorem qSin_sq_add_qCos_sq {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc 0 (legB z)) :
    qSin z s ^ 2 + qCos z s ^ 2 = 1 := by
  have hzl : 0 ≤ z := by linarith only [hz.1]
  have hzu : z ≤ 1 := by linarith only [hz.2]
  have hzb : 2 * z * s = legB z * (2 * legB z * s) := by
    linear_combination -2*s * legB_sq hzl
  rw [qSin, qCos, hzb]
  calc
    _ = (legA z^2 + legB z^2) * ((2 * legB z * s)^2 + (qDen z s)^2) := by ring
    _ = 1 := by
      rw [legs_sq hzl hzu, one_mul, show (qDen z s)^2 = 1 - 4 * z * s^2 from
        Real.sq_sqrt (qDen_rad_pos hz hs).le, mul_pow, mul_pow, legB_sq hzl]
      ring

private theorem qSin_neg {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc 0 (legB z)) :
    qSin z s < 0 := by
  obtain ⟨ha, _, hb, _⟩ := legs_bounds hz
  have hz₀ : 0 ≤ z := by linarith only [hz.1]
  have hz₁ : z ≤ 1 := by linarith only [hz.2]
  have hq := qDen_pos hz hs
  have hprod : 4 * z * s^2 < 1-z := by
    have hsc : s^2 ≤ z := by
      rw [← legB_sq hz₀]
      exact (sq_le_sq₀ hs.1 (by linarith only [hb])).2 hs.2
    have hsq : z^2 ≤ (39/100 : ℝ)^2 :=
      (sq_le_sq₀ hz₀ (by norm_num)).2 hz.2
    have hm := mul_le_mul_of_nonneg_left hsc (show 0 ≤ 4*z by positivity)
    nlinarith only [hm, hsq, hz.2]
  unfold qSin
  apply sub_neg.mpr
  apply (sq_lt_sq₀ (mul_nonneg (by positivity) hs.1) (mul_nonneg (show 0 ≤ legA z from Real.sqrt_nonneg _) hq.le)).mp
  rw [mul_pow, mul_pow, mul_pow, legA_sq hz₁,
    show qDen z s ^ 2 = 1 - 4 * z * s^2 from Real.sq_sqrt (qDen_rad_pos hz hs).le]
  nlinarith only [hprod]

theorem qCos_pos {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc 0 (legB z)) :
    0 < qCos z s := by
  have ha : 0 < legA z := by linarith only [(legs_bounds hz).1]
  have hb : 0 < legB z := by linarith only [(legs_bounds hz).2.2.1]
  have hq := qDen_pos hz hs
  unfold qCos
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (mul_nonneg (by positivity) hs.1)) (mul_pos hb hq)

private theorem qSin_mem {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc 0 (legB z)) :
    qSin z s ∈ Ioo (-1) 0 := by
  have hc := qCos_pos hz hs
  have hn := qSin_neg hz hs
  have hsq : qSin z s ^ 2 < 1 := by nlinarith only [qSin_sq_add_qCos_sq hz hs, sq_pos_of_pos hc]
  have h : -qSin z s < 1 := (sq_lt_sq₀ (neg_pos.mpr hn).le zero_le_one).mp
    (by simpa only [neg_pow_two, one_pow] using hsq)
  exact ⟨by linarith only [h], hn⟩

theorem sin_secondAngle {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc 0 (legB z)) :
    Real.sin (secondAngle z s) = qSin z s :=
  Real.sin_arcsin (qSin_mem hz hs).1.le ((qSin_mem hz hs).2.le.trans zero_le_one)

theorem cos_secondAngle {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc 0 (legB z)) :
    Real.cos (secondAngle z s) = qCos z s := by
  rw [secondAngle, Real.cos_arcsin]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (qCos_pos hz hs).le).mp
  have hh := qSin_sq_add_qCos_sq hz hs
  rw [Real.sq_sqrt (by nlinarith only [hh, sq_nonneg (qCos z s)])]
  linarith only [hh]

theorem secondAngle_mem {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc 0 (legB z)) :
    secondAngle z s ∈ Ioo (-(Real.pi / 2)) 0 :=
  ⟨Real.neg_pi_div_two_lt_arcsin.2 (qSin_mem hz hs).1, Real.arcsin_lt_zero.2 (qSin_mem hz hs).2⟩

private theorem sine_order_iff {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc 0 (legB z)) :
    -s ≤ qSin z s ↔ collapsedS z ≤ s := by
  have hzl : 0 ≤ z := by linarith only [hz.1]
  have hzu : z ≤ 1 := by linarith only [hz.2]
  have ha : 0 ≤ legA z := Real.sqrt_nonneg _
  have hd := D_pos hzl
  have hq := qDen_pos hz hs
  have hq2 : qDen z s ^ 2 = 1 - 4 * z * s^2 := Real.sq_sqrt (qDen_rad_pos hz hs).le
  have h₁ : -s ≤ qSin z s ↔ legA z * qDen z s ≤ (1 + 2*z)*s := by
    unfold qSin
    constructor <;> intro h <;> linarith only [h]
  rw [h₁, ← sq_le_sq₀ (mul_nonneg ha hq.le)
    (mul_nonneg (by positivity) hs.1), collapsedS, div_le_iff₀ hd,
    ← sq_le_sq₀ ha (mul_nonneg hs.1 hd.le), mul_pow, mul_pow, mul_pow,
    hq2, D_sq hzl, legA_sq hzu, Q]
  constructor <;> intro h <;> nlinarith only [h]

theorem angles_in_sector {z s : ℝ} (hz : z ∈ parameterBand)
    (hs : s ∈ Icc (collapsedS z) (legB z)) :
    (firstAngle s, secondAngle z s) ∈ angleSector z := by
  have hs' : s ∈ Icc 0 (legB z) := ⟨(collapsedS_pos hz).le.trans hs.1, hs.2⟩
  exact ⟨by
      rw [← Real.arcsin_neg]
      exact Real.monotone_arcsin (neg_le_neg hs.2),
    Real.monotone_arcsin ((sine_order_iff hz hs').2 hs.1),
    (secondAngle_mem hz hs').2⟩

theorem xForAngle_eq_scalarX {z s q : ℝ} (hz : z ∈ parameterBand)
    (hs : s ∈ Icc 0 (legB z)) (hc : Real.cos q = qCos z s) (hq : Real.sin q = qSin z s) :
    xForAngle z q = scalarX z s := by
  let a := legA z
  let b := legB z
  let d := qDen z s
  have hz₀ : 0 ≤ z := by linarith only [hz.1]
  have hz₁ : z ≤ 1 := by linarith only [hz.2]
  have hab : a ^ 2 + b ^ 2 = 1 := legs_sq hz₀ hz₁
  have hb : b ^ 2 = z := legB_sq hz₀
  have ha : a ^ 2 = 1-z := legA_sq hz₁
  have hdp : 0 < d := qDen_pos hz hs
  rw [xForAngle, hc, hq, qSin, qCos, scalarX]
  change b * (2*a - 3*a*(a*(2*b*s)+b*d) + b*(2*z*s - a*d)) /
      (b*(a*(2*b*s)+b*d) - a*(2*z*s - a*d)) =
      2*b*(a - b*(3-4*z)*s) / d - 4*a*z
  have hden : b*(a*(2*b*s)+b*d) - a*(2*z*s - a*d) = d := by
    linear_combination d * hab + 2*a*s * hb
  rw [hden]
  field_simp [hdp.ne']
  linear_combination -6*b^2*s*ha - 4*a*d*hb

theorem balance_eq_scalar_mul {z s p q : ℝ} (hz : z ∈ parameterBand)
    (hs : s ∈ Icc 0 (legB z)) (hps : Real.sin p = -s) (hpc : Real.cos p = pCos s)
    (hqs : Real.sin q = qSin z s) (hqc : Real.cos q = qCos z s) :
    balanceEquation z p q = legB z * pCos s * scalarResidual z s := by
  rw [balanceEquation, xForAngle_eq_scalarX hz hs hqc hqs, hps, hpc, scalarResidual, mul_add]
  have h : pCos s ≠ 0 := (pCos_pos hz hs).ne'
  have hcancel : legB z * pCos s * ((legA z - legB z * s) / pCos s) =
      legB z * (legA z - legB z * s) := by
    rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ h]
  rw [hcancel]
  have hb := legB_sq (show 0 ≤ z by linarith only [hz.1])
  linear_combination s * hb

/-- Reconstruct the two atlas angles from a scalar zero in the sector. -/
theorem angles_residual_eq_zero {z s : ℝ} (hz : z ∈ parameterBand)
    (hs : s ∈ Icc (collapsedS z) (legB z)) (hf : scalarResidual z s = 0) :
    residual z (firstAngle s, secondAngle z s) = 0 := by
  have hs' : s ∈ Icc 0 (legB z) := ⟨(collapsedS_pos hz).le.trans hs.1, hs.2⟩
  have hp := sin_firstAngle hz hs'
  have hsine := sin_secondAngle hz hs'
  have hcos := cos_secondAngle hz hs'
  have hz₀ : 0 ≤ z := by linarith only [hz.1]
  have hab := legs_sq hz₀ (show z ≤ 1 by linarith only [hz.2])
  have hb := legB_sq hz₀
  apply Prod.ext
  · change contactEquation z _ _ = 0
    rw [contactEquation, hp, hsine, hcos, qSin, qCos]
    linear_combination 2 * legB z * s * (hab - hb)
  · change balanceEquation z _ _ = 0
    rw [balance_eq_scalar_mul hz hs' hp (cos_firstAngle _) hsine hcos, hf, mul_zero]

/-- Every root in the prescribed sector comes from the scalar equation. -/
theorem angles_of_atlas_root {z p q : ℝ} (hz : z ∈ parameterBand)
    (hs : (p,q) ∈ angleSector z) (hr : residual z (p,q) = 0) :
    ∃ s ∈ Icc (collapsedS z) (legB z), scalarResidual z s = 0 ∧
      (p,q) = (firstAngle s, secondAngle z s) := by
  obtain ⟨hp₀, hpq, hq₀⟩ : -Real.arcsin (legB z) ≤ p ∧ p ≤ q ∧ q < 0 := hs
  have hz₀ : 0 < z := by linarith only [hz.1]
  have hz₁ : z < 1 := by linarith only [hz.2]
  have hb := legB_pos hz₀
  have hba : legB z < 1 := by linarith only [(legs_bounds hz).2.2.2]
  have hpp : -(Real.pi / 2) < p := (neg_lt_neg (Real.arcsin_lt_pi_div_two.2 hba)).trans_le hp₀
  have hpm : p ∈ Ioo (-(Real.pi / 2)) 0 := ⟨hpp, hpq.trans_lt hq₀⟩
  have hqm : q ∈ Ioo (-(Real.pi / 2)) 0 := ⟨hpp.trans_le hpq, hq₀⟩
  have hπ : (0 : ℝ) < Real.pi / 2 := by positivity
  have hpI : p ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨hpp.le, hpm.2.le.trans hπ.le⟩
  have hqI : q ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨hqm.1.le, hqm.2.le.trans hπ.le⟩
  let s := -Real.sin p
  have hsl : 0 < s := by
    dsimp only [s]
    rw [neg_pos]
    have h := Real.strictMonoOn_sin hpI (show (0 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)
      from ⟨by linarith only [hπ], hπ.le⟩) hpm.2
    simpa using h
  have hsu : s ≤ legB z := by
    dsimp only [s]
    rw [neg_le]
    have hv := Real.strictMonoOn_sin.monotoneOn
      (show -Real.arcsin (legB z) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)
        from ⟨neg_le_neg (Real.arcsin_le_pi_div_two _),
          neg_le.mpr (Real.neg_pi_div_two_le_arcsin _)⟩) hpI hp₀
    rwa [Real.sin_neg, Real.sin_arcsin (by linarith only [hb]) hba.le] at hv
  have hs' : s ∈ Icc 0 (legB z) := ⟨hsl.le, hsu⟩
  have hab := legs_sq hz₀.le hz₁.le
  have hb2 := legB_sq hz₀.le
  have hc : legA z * Real.cos q + legB z * Real.sin q = 2 * legB z * s := by
    have h : contactEquation z p q = 0 := congrArg Prod.fst hr
    unfold contactEquation at h
    unfold s
    linarith only [h]
  let d := legB z * Real.cos q - legA z * Real.sin q
  have hd : 0 < d := angle_denominator_pos hz₀ hz₁ hqm
  have hd' : d ^ 2 + (legA z * Real.cos q + legB z * Real.sin q)^2 = 1 := by
    calc
      _ = (legA z^2 + legB z^2) * (Real.sin q^2 + Real.cos q^2) := by dsimp [d]; ring
      _ = _ := by rw [hab, Real.sin_sq_add_cos_sq, mul_one]
  rw [hc, mul_pow, mul_pow, hb2] at hd'
  have hd_eq : qDen z s = d := by
    unfold qDen
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hd.le).mp
    rw [Real.sq_sqrt (qDen_rad_pos hz hs').le]
    linarith only [hd']
  have hqs : Real.sin q = qSin z s := by
    rw [qSin, hd_eq]
    dsimp only [d]
    linear_combination -Real.sin q * hab + legB z * hc + 2 * s * hb2
  have hqc : Real.cos q = qCos z s := by
    rw [qCos, hd_eq]
    dsimp only [d]
    linear_combination - Real.cos q * hab + legA z * hc
  have hpq' : -s ≤ qSin z s := by
    rw [← hqs]
    dsimp only [s]
    rw [neg_neg]
    exact Real.strictMonoOn_sin.monotoneOn hpI hqI hpq
  have hf : balanceEquation z p q = 0 := congrArg Prod.snd hr
  have he₁ : p = firstAngle s := by
    dsimp only [firstAngle, s]
    rw [neg_neg, Real.arcsin_sin hpI.1 hpI.2]
  have he₂ : q = secondAngle z s := by
    rw [secondAngle, ← hqs, Real.arcsin_sin hqI.1 hqI.2]
  have hpc : Real.cos p = pCos s := he₁.symm ▸ cos_firstAngle s
  rw [balance_eq_scalar_mul hz hs' (by simp [s]) hpc hqs hqc] at hf
  exact ⟨s, ⟨(sine_order_iff hz hs').1 hpq', hsu⟩,
    (mul_eq_zero.mp hf).resolve_left (mul_pos hb (pCos_pos hz hs')).ne', Prod.ext he₁ he₂⟩

end Bellman.SO2.S28
