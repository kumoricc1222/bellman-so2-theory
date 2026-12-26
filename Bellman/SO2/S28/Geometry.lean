import Bellman.SO2.S28.Branch
import Bellman.SO2.PathLength

/-!
# The atlas's three tangent directions and its two circular arcs

All points in this file use the atlas's (N, JN) frame. This is a positive
rotation of the physical coordinate frame. The two arc centers are O and D-O.
-/

open Set
open scoped ENNReal

namespace Bellman.SO2.S28

noncomputable def radius (z : ℝ) : ℝ := legA z * legB z

noncomputable def endPoint (z q : ℝ) : ℂ :=
  ⟨legB z * xForAngle z q + radius z, -legA z * xForAngle z q + z⟩

noncomputable def arcCenter (z q : ℝ) : ℂ := ⟨legB z * xForAngle z q, z⟩

noncomputable def halfTangent (q : ℝ) : ℝ := Real.sin q / (1 + Real.cos q)

noncomputable def firstCorner (z q : ℝ) : ℂ :=
  ⟨(endPoint z q).re, z + radius z * halfTangent q⟩

noncomputable def oppositeCorner (z q : ℝ) : ℂ := endPoint z q - firstCorner z q

noncomputable def arcPoint (z q t : ℝ) : ℂ := arcAt (arcCenter z q) (radius z) t

noncomputable def initialLength (z p q : ℝ) : ℝ := dot (arcCenter z q) (tangent p)

noncomputable def exitLength (z q : ℝ) : ℝ := -radius z * halfTangent q

noncomputable def middleLength (z q : ℝ) : ℝ := (endPoint z q).re / (-Real.sin q)

theorem radius_pos {z : ℝ} (hz : z ∈ parameterBand) : 0 < radius z :=
  mul_pos (legA_pos (by linarith only [hz.2])) (legB_pos (by linarith only [hz.1]))

theorem sector_angle_mem {z p q : ℝ} (hz : z ∈ parameterBand) (h : (p,q) ∈ angleSector z) :
    p ∈ Ioo (-(Real.pi/2)) 0 ∧ q ∈ Ioo (-(Real.pi/2)) 0 := by
  obtain ⟨h₀, h₁, h₂⟩ : -Real.arcsin (legB z) ≤ p ∧ p ≤ q ∧ q < 0 := h
  have hb : legB z < 1 := by linarith only [(legs_bounds hz).2.2.2]
  have hp := (neg_lt_neg (Real.arcsin_lt_pi_div_two.2 hb)).trans_le h₀
  exact ⟨⟨hp, h₁.trans_lt h₂⟩, ⟨hp.trans_le h₁, h₂⟩⟩

theorem sector_sin_bounds {z p q : ℝ} (hz : z ∈ parameterBand) (h : (p,q) ∈ angleSector z) :
    -legB z ≤ Real.sin p ∧ Real.sin p ≤ Real.sin q ∧ Real.sin q < 0 := by
  obtain ⟨hp,hq⟩ := sector_angle_mem hz h
  obtain ⟨h₀, h₁, _⟩ : -Real.arcsin (legB z) ≤ p ∧ p ≤ q ∧ q < 0 := h
  have hπ : (0 : ℝ) < Real.pi / 2 := by positivity
  have hp' : p ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨hp.1.le, hp.2.le.trans hπ.le⟩
  have hq' : q ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨hq.1.le, hq.2.le.trans hπ.le⟩
  have ht : -Real.arcsin (legB z) ∈ Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨neg_le_neg (Real.arcsin_le_pi_div_two _), neg_le.2 (Real.neg_pi_div_two_le_arcsin _)⟩
  have h_first := Real.strictMonoOn_sin.monotoneOn ht hp' h₀
  rw [Real.sin_neg, Real.sin_arcsin (by linarith only [(legs_bounds hz).2.2.1])
    (by linarith only [(legs_bounds hz).2.2.2])] at h_first
  have hs := Real.strictMonoOn_sin hq' (show (0 : ℝ) ∈ Icc (-(Real.pi/2)) (Real.pi/2)
    from ⟨by linarith only [hπ], hπ.le⟩) hq.2
  exact ⟨h_first, Real.strictMonoOn_sin.monotoneOn hp' hq' h₁, by simpa using hs⟩

theorem cos_pos_of_sector_angle {t : ℝ} (h : t ∈ Ioo (-(Real.pi/2)) 0) : 0 < Real.cos t :=
  Real.cos_pos_of_mem_Ioo ⟨h.1, h.2.trans (by positivity)⟩

private theorem initialLength_formula (z p q : ℝ) :
    initialLength z p q = -(legB z * xForAngle z q) * Real.sin p + z * Real.cos p := by
  unfold initialLength dot
  simp [arcCenter]

private theorem halfTangent_sin {q : ℝ} (hq : 0 < Real.cos q) :
    halfTangent q * Real.sin q = 1 - Real.cos q := by
  unfold halfTangent
  field_simp [show (1 + Real.cos q) ≠ 0 by positivity]
  linear_combination Real.sin_sq_add_cos_sq q

private theorem halfTangent_times {q : ℝ} (hq : 0 < Real.cos q) :
    halfTangent q * (1 + Real.cos q) = Real.sin q :=
  div_mul_cancel₀ _ (by positivity)

private theorem x_contact {z q : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (-(Real.pi/2)) 0) :
    (legB z * Real.cos q - legA z * Real.sin q) * xForAngle z q =
      legB z * (2 * legA z - 3 * legA z * Real.cos q + legB z * Real.sin q) := by
  have hden := angle_denominator_pos hz.1 hz.2 hq
  rw [xForAngle, mul_comm, div_mul_cancel₀ _ hden.ne']

theorem first_tangent {z p q : ℝ} (h : balanceEquation z p q = 0) :
    arcPoint z q p = initialLength z p q • tangent p := by
  have ht := Real.sin_sq_add_cos_sq p
  change legB z * xForAngle z q * Real.cos p + z * Real.sin p + radius z = 0 at h
  apply Complex.ext
  · simp only [arcPoint, arcAt, Complex.add_re, arcCenter, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, cis_re, Complex.smul_re, tangent_re, smul_eq_mul,
      initialLength_formula]
    linear_combination Real.cos p * h - (legB z * xForAngle z q) * ht
  · simp only [arcPoint, arcAt, Complex.add_im, arcCenter, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, cis_im, Complex.smul_im, tangent_im, smul_eq_mul,
      initialLength_formula]
    linear_combination Real.sin p * h - z * ht

theorem exit_tangent {z q : ℝ} (hq : 0 < Real.cos q) :
    firstCorner z q - arcPoint z q q = exitLength z q • tangent q := by
  apply Complex.ext
  · simp only [firstCorner, endPoint, arcPoint, arcAt, Complex.sub_re, Complex.add_re, arcCenter,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, cis_re, Complex.smul_re, tangent_re,
      smul_eq_mul, zero_mul, sub_zero, exitLength]
    linear_combination -radius z * halfTangent_sin hq
  · simp only [firstCorner, arcPoint, arcAt, Complex.sub_im, Complex.add_im, arcCenter,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, cis_im, Complex.smul_im, tangent_im,
      smul_eq_mul, zero_mul, add_zero, exitLength]
    linear_combination radius z * halfTangent_times hq

theorem middle_tangent_of_mem {z q : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (-(Real.pi/2)) 0) :
    oppositeCorner z q - firstCorner z q = middleLength z q • tangent (-q) := by
  have hs : Real.sin q < 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hq.2) (by linarith only [hq.1, Real.pi_pos])
    simpa using h
  have hc := cos_pos_of_sector_angle hq
  have h₁ := x_contact hz hq
  have h₂ := halfTangent_sin hc
  have hb := legB_sq (show 0 ≤ z by linarith only [hz.1])
  apply Complex.ext
  · simp only [oppositeCorner, Complex.sub_re, firstCorner, endPoint, Complex.smul_re,
      tangent_re, Real.sin_neg, neg_neg, smul_eq_mul, middleLength]
    rw [div_mul_eq_mul_div, div_neg, mul_div_cancel_right₀ _ hs.ne]
    ring
  · simp only [oppositeCorner, Complex.sub_im, firstCorner, endPoint, Complex.smul_im,
      tangent_im, Real.cos_neg, smul_eq_mul, middleLength]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (neg_ne_zero.mpr hs.ne)).2
    unfold radius
    linear_combination -h₁ + 2 * (legA z * legB z) * h₂ - Real.sin q * hb

theorem middle_tangent {z q : ℝ} (hz : z ∈ parameterBand) (hq : q ∈ Ioo (-(Real.pi/2)) 0) :
    oppositeCorner z q - firstCorner z q = middleLength z q • tangent (-q) :=
  middle_tangent_of_mem ⟨by linarith only [hz.1],by linarith only [hz.2]⟩ hq

theorem initialLength_pos {z p q : ℝ} (hz : z ∈ parameterBand)
    (hs : (p,q) ∈ angleSector z) (hf : balanceEquation z p q = 0) :
    0 < initialLength z p q := by
  have hc := cos_pos_of_sector_angle (sector_angle_mem hz hs).1
  have hsin := (sector_sin_bounds hz hs).1
  have hb := legB_sq (show 0 ≤ z by linarith only [hz.1])
  have hr := radius_pos hz
  have h_a := (legs_bounds hz).2.1
  have hu := mul_le_mul_of_nonneg_left hsin hr.le
  have h : 0 < z + radius z * Real.sin p := by
    calc
      0 < (1 - legA z) * z := mul_pos (by linarith only [h_a]) (by linarith only [hz.1])
      _ = z + radius z * -legB z := by
        unfold radius
        linear_combination legA z * hb
      _ ≤ _ := add_le_add_left hu _
  have he : initialLength z p q * Real.cos p = z + radius z * Real.sin p := by
    rw [initialLength_formula]
    change legB z * xForAngle z q * Real.cos p + z * Real.sin p + radius z = 0 at hf
    linear_combination -Real.sin p * hf + z * Real.sin_sq_add_cos_sq p
  exact pos_of_mul_pos_left (he ▸ h) hc.le

theorem exitLength_pos {z p q : ℝ} (hz : z ∈ parameterBand) (hs : (p,q) ∈ angleSector z) :
    0 < exitLength z q := mul_pos_of_neg_of_neg (neg_neg_of_pos (radius_pos hz))
  (div_neg_of_neg_of_pos (sector_sin_bounds hz hs).2.2
    (by have := cos_pos_of_sector_angle (sector_angle_mem hz hs).2; positivity))

theorem endpoint_re_pos {z p q : ℝ} (hz : z ∈ parameterBand) (hs : (p,q) ∈ angleSector z)
    (hf : balanceEquation z p q = 0) : 0 < (endPoint z q).re := by
  let r := -Real.sin p
  let c := Real.cos p
  let R := radius z
  have hc : 0 < c := cos_pos_of_sector_angle (sector_angle_mem hz hs).1
  have hcb : c ≤ 1 := Real.cos_le_one _
  have hb₂ := legB_sq (show 0 ≤ z by linarith only [hz.1])
  have ha := (legs_bounds hz).2.1
  have hR : 0 < R := radius_pos hz
  obtain ⟨hl, hm, hu⟩ := sector_sin_bounds hz hs
  have hr : 0 < r := neg_pos.mpr (hm.trans_lt hu)
  have hrb : r ≤ legB z := neg_le.mp hl
  have hsq : 1 - c ≤ r^2 := by
    have h : r^2 + c^2 = 1 := by simp only [r,c,neg_pow_two, Real.sin_sq_add_cos_sq]
    nlinarith only [h, mul_nonneg hc.le (sub_nonneg.2 hcb)]
  have hRb : R * legB z = legA z * z := by
    unfold R radius
    rw [mul_assoc, ← pow_two, hb₂]
  have hRz : R * legB z < z := by
    rw [hRb]
    have hzz : 0 < z := by linarith only [hz.1]
    nlinarith only [mul_pos (show 0 < 1-legA z by linarith only [ha]) hzz]
  have hgap : R * (1-c) < z * r := by
    calc
      _ ≤ R * r^2 := mul_le_mul_of_nonneg_left hsq hR.le
      _ = (R*r)*r := by ring
      _ < _ := mul_lt_mul_of_pos_right
        ((mul_le_mul_of_nonneg_left hrb hR.le).trans_lt hRz) hr
  have he : (endPoint z q).re * c = z*r - R * (1-c) := by
    simp only [endPoint, c, r, R]
    change legB z * xForAngle z q * Real.cos p + z * Real.sin p + radius z = 0 at hf
    linear_combination hf
  exact pos_of_mul_pos_left (by rw [he]; exact sub_pos.mpr hgap) hc.le

theorem middleLength_pos {z p q : ℝ} (hz : z ∈ parameterBand) (hs : (p,q) ∈ angleSector z)
    (hf : balanceEquation z p q = 0) : 0 < middleLength z q :=
  div_pos (endpoint_re_pos hz hs hf) (neg_pos.mpr (sector_sin_bounds hz hs).2.2)

theorem endpoint_im_ge {z p q : ℝ} (hz : z ∈ parameterBand) (hs : (p,q) ∈ angleSector z)
    (hf : balanceEquation z p q = 0) : legA z ≤ (endPoint z q).im := by
  let a := legA z
  let b := legB z
  let r := -Real.sin p
  let c := Real.cos p
  have ha : 0 < a := legA_pos (by linarith only [hz.2])
  have hb : 0 < b := legB_pos (by linarith only [hz.1])
  have hc : 0 < c := cos_pos_of_sector_angle (sector_angle_mem hz hs).1
  have ha₂ : a^2 = 1-z := legA_sq (by linarith only [hz.2])
  have hb₂ : b^2 = z := legB_sq (by linarith only [hz.1])
  have hc₂ : c^2 = 1-r^2 := by
    dsimp only [c,r]
    nlinarith only [Real.sin_sq_add_cos_sq p]
  obtain ⟨hal, hau, _, _⟩ := legs_bounds hz
  have hr : r ≤ b := neg_le.mp (sector_sin_bounds hz hs).1
  have hag : 0 ≤ a-z := by unfold a; linarith only [hal, hz.2]
  have h_ab : a-z ≤ a-b*r := by nlinarith only [mul_le_mul_of_nonneg_left hr hb.le, hb₂]
  have h₁ : 0 ≤ 1-2*a*z := by
    have hzz : 0 ≤ z := by linarith only [hz.1]
    have hm := mul_le_mul hau hz.2 hzz (show (0 : ℝ) ≤ 21/25 by norm_num)
    change 0 ≤ 1-2*legA z*z
    linarith only [hm]
  have h₂ : 0 ≤ a*(1+z)-1 := by
    have hm := mul_le_mul hal (show (1+3/10 : ℝ) ≤ 1+z by linarith only [hz.1])
      (by norm_num : (0 : ℝ) ≤ 1+3/10) ha.le
    change 0 ≤ legA z*(1+z)-1
    linarith only [hm]
  have hfct : 0 ≤ b*(2*a-1) - (1-2*a*z)*r := by
    have hmul := mul_le_mul_of_nonneg_left hr h₁
    nlinarith only [hmul, mul_nonneg hb.le h₂]
  have hsq : (a*(a-b*r))^2 - ((a-z)*c)^2 =
      (b-r) * (b*(2*a-1) - (1-2*a*z)*r) := by
    rw [mul_pow, mul_pow, hc₂]
    linear_combination
      ((a^2 + 1-z) - 1 - 2*b*r + (1+b^2)*r^2) * ha₂
        + ((1-z)*r^2 - (2*a-1)) * hb₂ + 2*b*r*(1-a)*ha₂
  have hle : (a-z)*c ≤ a*(a-b*r) :=
    (sq_le_sq₀ (mul_nonneg hag hc.le) (mul_nonneg ha.le (hag.trans h_ab))).mp
      (sub_nonneg.mp (hsq ▸ mul_nonneg (sub_nonneg.2 hr) hfct))
  have hbal : b * xForAngle z q * c = z*r - a*b := by
    dsimp only [a,b,c,r]
    unfold balanceEquation at hf
    linarith only [hf]
  apply (mul_le_mul_right hc).mp
  change a*c ≤ (-a*xForAngle z q + z)*c
  have hsub : xForAngle z q*c = b*r-a := by
    apply (mul_right_cancel₀ hb.ne')
    linear_combination hbal - r*hb₂
  have hmul : a*(xForAngle z q*c) = a*(b*r-a) := by rw [hsub]
  nlinarith only [hle, hmul]

theorem straight_sum_of_mem {z p q : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (-(Real.pi/2)) 0)
    (hf : contactEquation z p q = 0) :
    2*initialLength z p q + 2*exitLength z q + middleLength z q =
      radius z * ((2*legB z * Real.cos p - legB z * Real.cos q - 3*legA z * Real.sin q) / legA z) := by
  have hc := cos_pos_of_sector_angle hq
  have ha := legA_pos (show z < 1 by linarith only [hz.2])
  have hb := legB_sq (show 0 ≤ z by linarith only [hz.1])
  have hmid := congrArg (dot (tangent (-q))) (middle_tangent_of_mem hz hq)
  rw [dot_smul, dot_self, norm_tangent, one_pow, mul_one] at hmid
  rw [initialLength_formula, exitLength, ← hmid]
  unfold dot contactEquation at *
  simp only [oppositeCorner, Complex.sub_re, Complex.sub_im, firstCorner, endPoint, tangent_re,
    tangent_im, Real.sin_neg, neg_neg, Real.cos_neg] at *
  have hRh : radius z * (2 * legB z * Real.cos p - legB z * Real.cos q -
      3 * legA z * Real.sin q) / legA z =
      legB z * (2 * legB z * Real.cos p - legB z * Real.cos q - 3 * legA z * Real.sin q) := by
    unfold radius
    rw [mul_assoc, mul_div_cancel_left₀ _ ha.ne']
  rw [← mul_div_assoc, hRh]
  have ht := halfTangent_times hc
  unfold radius
  linear_combination -xForAngle z q * hf - 2 * (legA z * legB z) * ht
    - (2 * Real.cos p - Real.cos q) * hb

theorem straight_sum {z p q : ℝ} (hz : z ∈ parameterBand) (hs : (p,q) ∈ angleSector z)
    (hf : contactEquation z p q = 0) :
    2*initialLength z p q + 2*exitLength z q + middleLength z q =
      radius z * ((2*legB z*Real.cos p-legB z*Real.cos q-3*legA z*Real.sin q)/legA z) :=
  straight_sum_of_mem ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
    (sector_angle_mem hz hs).2 hf

private noncomputable def secondArc (z p q : ℝ) :
    Path (endPoint z q - arcPoint z q q) (endPoint z q - arcPoint z q p) :=
  (arcPath (endPoint z q - arcCenter z q) (-(radius z : ℂ)) p q).symm.cast
    (by unfold arcPoint arcAt; ring) (by unfold arcPoint arcAt; ring)

/-- Five straight segments and the two centrally symmetric arcs. -/
noncomputable def fiveLinePath (z p q : ℝ) : Path 0 (endPoint z q) :=
  let first := (segmentPath 0 (arcPoint z q p)).trans
    ((arcPath (arcCenter z q) (radius z) p q).trans
      (segmentPath (arcPoint z q q) (firstCorner z q)))
  let last := (segmentPath (oppositeCorner z q) (endPoint z q - arcPoint z q q)).trans
    ((secondArc z p q).trans (segmentPath (endPoint z q - arcPoint z q p) (endPoint z q)))
  first.trans ((segmentPath (firstCorner z q) (oppositeCorner z q)).trans last)

noncomputable def candidate (z : Icc e27 S29.e28) : Curve :=
  (fiveLinePath z (branchAngles z).1 (branchAngles z).2).toContinuousMap

theorem length_fiveLinePath {z p q : ℝ} (hz : z ∈ parameterBand) (hs : (p,q) ∈ angleSector z)
    (h : residual z (p,q) = 0) :
    length (fiveLinePath z p q).toContinuousMap = ENNReal.ofReal (atlasLength z p q) := by
  have hpq : p ≤ q := hs.2.1
  have hf : contactEquation z p q = 0 := congrArg Prod.fst h
  have hg : balanceEquation z p q = 0 := congrArg Prod.snd h
  have ha := initialLength_pos hz hs hg
  have hb := exitLength_pos hz hs
  have hm := middleLength_pos hz hs hg
  have hr := radius_pos hz
  have hx := mul_nonneg hr.le (sub_nonneg.2 hpq)
  have hq := (sector_angle_mem hz hs).2
  have hA : ‖arcPoint z q p‖ = initialLength z p q := by
    rw [first_tangent hg, norm_smul, Real.norm_of_nonneg ha.le, norm_tangent, mul_one]
  have hB : ‖firstCorner z q - arcPoint z q q‖ = exitLength z q := by
    rw [exit_tangent (cos_pos_of_sector_angle hq), norm_smul, Real.norm_of_nonneg hb.le,
      norm_tangent, mul_one]
  have hM : ‖oppositeCorner z q - firstCorner z q‖ = middleLength z q := by
    rw [middle_tangent hz hq, norm_smul, Real.norm_of_nonneg hm.le, norm_tangent, mul_one]
  have hsym : length (secondArc z p q).toContinuousMap =
      ENNReal.ofReal (radius z*(q-p)) := by
    change length ((arcPath (endPoint z q - arcCenter z q) (-(radius z : ℂ)) p q).symm).toContinuousMap = _
    rw [length_path_symm, length_arcPath _ _ hpq, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hlastB : endPoint z q - arcPoint z q q - oppositeCorner z q =
      firstCorner z q - arcPoint z q q := by unfold oppositeCorner; abel
  have hlastA : endPoint z q - (endPoint z q - arcPoint z q p) = arcPoint z q p := by abel
  unfold fiveLinePath
  dsimp only
  simp only [length_path_trans, length_segmentPath, length_arcPath _ _ hpq, Complex.norm_real,
    Real.norm_of_nonneg hr.le, sub_zero, hlastB, hlastA, hA, hB, hM, hsym]
  have hmid := straight_sum hz hs hf
  rw [← ENNReal.ofReal_add hx ha.le, ← ENNReal.ofReal_add hb.le (add_nonneg hx ha.le),
    ← ENNReal.ofReal_add hm.le (add_nonneg hb.le (add_nonneg hx ha.le)),
    ← ENNReal.ofReal_add hx hb.le, ← ENNReal.ofReal_add ha.le (add_nonneg hx hb.le),
    ← ENNReal.ofReal_add (add_nonneg ha.le (add_nonneg hx hb.le))
      (add_nonneg hm.le (add_nonneg hb.le (add_nonneg hx ha.le)))]
  congr 1
  unfold atlasLength
  change _ = radius z * _
  linear_combination hmid

theorem arc_mem_path {O v : ℂ} {p q t : ℝ} (ht : t ∈ Icc p q) :
    arcAt O v t ∈ range (arcPath O v p q) := by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with h | h
  · have he : t = p := (ht.2.trans h.ge).antisymm ht.1
    exact ⟨0, by rw [Path.source, he]⟩
  · have hd := sub_pos.2 h
    refine ⟨⟨(t-p)/(q-p), div_nonneg (sub_nonneg.2 ht.1) hd.le, (div_le_one hd).2 ?_⟩, ?_⟩
    · linarith only [ht.2]
    · change arcAt O v (p+(q-p)*((t-p)/(q-p))) = arcAt O v t
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd.ne', add_sub_cancel]

/-- The points needed for the support proof occur together with their reflections. -/
noncomputable def supportPoints (z p q : ℝ) : Set ℂ :=
  {0, endPoint z q, firstCorner z q, oppositeCorner z q} ∪ arcPoint z q '' Icc p q

theorem supportPoints_mem_path {z p q : ℝ} {w : ℂ} (hw : w ∈ supportPoints z p q) :
    w ∈ range (fiveLinePath z p q) ∧ endPoint z q - w ∈ range (fiveLinePath z p q) := by
  have h₁ : (0 : ℂ) ∈ range (fiveLinePath z p q) := ⟨0, (fiveLinePath z p q).source⟩
  have h₂ : endPoint z q ∈ range (fiveLinePath z p q) := ⟨1, (fiveLinePath z p q).target⟩
  have h₃ : firstCorner z q ∈ range (fiveLinePath z p q) := by
    simp only [fiveLinePath, Path.trans_range]
    exact Or.inl (Or.inr (Or.inr ⟨1, Path.target _⟩))
  have h₄ : oppositeCorner z q ∈ range (fiveLinePath z p q) := by
    simp only [fiveLinePath, Path.trans_range]
    exact Or.inr (Or.inl ⟨1, Path.target _⟩)
  rcases hw with h | ⟨t, ht, rfl⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨h₁, by simpa only [sub_zero] using h₂⟩
    · exact ⟨h₂, by simpa only [sub_self] using h₁⟩
    · exact ⟨h₃, h₄⟩
    · exact ⟨h₄, by simpa only [oppositeCorner, sub_sub_cancel] using h₃⟩
  · constructor
    · simp only [fiveLinePath, Path.trans_range]
      exact Or.inl (Or.inr (Or.inl (arc_mem_path ht)))
    · simp only [fiveLinePath, Path.trans_range]
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      rw [secondArc, Path.cast_coe, Path.symm_range]
      have he : endPoint z q - arcPoint z q t =
          arcAt (endPoint z q - arcCenter z q) (-(radius z : ℂ)) t := by
        unfold arcPoint arcAt
        ring
      rw [he]
      exact arc_mem_path ht

theorem length_candidate (z : Icc e27 S29.e28) :
    length (candidate z) =
      ENNReal.ofReal (atlasLength z (branchAngles z).1 (branchAngles z).2) :=
  length_fiveLinePath (e27_e28_subset_parameterBand z.2) (branchAngles_spec z).1 (branchAngles_spec z).2

theorem candidate_rectifiable (z : Icc e27 S29.e28) : Rectifiable (candidate z) := by
  unfold Rectifiable
  rw [length_candidate]
  exact ENNReal.ofReal_ne_top

end Bellman.SO2.S28
