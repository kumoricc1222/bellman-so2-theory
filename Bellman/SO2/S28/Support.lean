import Bellman.SO2.S28.Geometry
import Bellman.SO2.Harmonic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# All-rotation support for the S28 path

It suffices to give support witnesses. The hypotenuse arc gives the exact
threshold on its direction interval. Five other intervals admit witnesses
using only the corners or endpoints, with a harmonic lower bound.
-/

open Set
open scoped ENNReal

namespace Bellman.SO2.S28

noncomputable def theta (z : ℝ) : ℝ := Real.arcsin (legB z)

noncomputable def eta (z : ℝ) : ℝ := Real.pi/2 - theta z

noncomputable def xDir (z t : ℝ) : ℂ := cis (t-eta z)

noncomputable def yDir (z t : ℝ) : ℂ := cis (t+theta z)

theorem theta_sin {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    Real.sin (theta z) = legB z :=
  Real.sin_arcsin (by linarith only [show 0 ≤ legB z from Real.sqrt_nonneg _])
    (Real.sqrt_le_one.mpr hz.2.le)

theorem theta_cos {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    Real.cos (theta z) = legA z := by
  rw [theta, Real.cos_arcsin, legB_sq (by linarith only [hz.1]), legA]

theorem theta_mem {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    theta z ∈ Ioo 0 (Real.pi/2) :=
  ⟨Real.arcsin_pos.2 (legB_pos (by linarith only [hz.1])),
    Real.arcsin_lt_pi_div_two.2 ((sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by change (Real.sqrt z)^2 < 1^2; rw [Real.sq_sqrt hz.1.le, one_pow]; exact hz.2))⟩

private theorem xDir_zero {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    xDir z 0 = ⟨legB z, -legA z⟩ := by
  apply Complex.ext
  · rw [xDir, zero_sub, cis_re, Real.cos_neg, eta, Real.cos_pi_div_two_sub, theta_sin hz]
  · rw [xDir, zero_sub, cis_im, Real.sin_neg, eta, Real.sin_pi_div_two_sub, theta_cos hz]

private theorem yDir_zero {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    yDir z 0 = ⟨legA z, legB z⟩ := by
  apply Complex.ext <;> simp [yDir, theta_sin hz, theta_cos hz]

private theorem xDir_shift (z t : ℝ) : xDir z t = cis t * xDir z 0 := by
  simp only [xDir, zero_sub, sub_eq_add_neg, cis_add, cis_zero, one_mul]

private theorem yDir_shift (z t : ℝ) : yDir z t = cis t * yDir z 0 := by
  simp only [yDir, zero_add, cis_add]

private theorem firstNormal_eq_neg_xDir {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    firstNormal (legA z) (legB z) * cis t = -xDir z t := by
  have he : firstNormal (legA z) (legB z) = -xDir z 0 := by
    rw [xDir_zero hz]
    apply Complex.ext <;> simp [firstNormal]
  rw [he, neg_mul, mul_comm (xDir z 0) (cis t), ← xDir_shift]

private theorem secondNormal_eq_neg_yDir {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    secondNormal (legA z) (legB z) * cis t = -yDir z t := by
  have he : secondNormal (legA z) (legB z) = -yDir z 0 := by
    rw [yDir_zero hz]
    apply Complex.ext <;> simp [secondNormal]
  rw [he, neg_mul, mul_comm (yDir z 0) (cis t), ← yDir_shift]

private theorem directions_balance {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    legB z • xDir z t + legA z • yDir z t = cis t := by
  have h := normals_balance (legA z) (legB z) (cis t)
  rw [firstNormal_eq_neg_xDir hz, secondNormal_eq_neg_yDir hz, smul_neg, smul_neg,
    legs_sq (by linarith only [hz.1]) (by linarith only [hz.2]), sub_self, zero_smul] at h
  linear_combination -h

noncomputable def witness (z q t : ℝ) (X Y H : ℂ) : ℝ :=
  legB z * dot (xDir z t) X + legA z * dot (yDir z t) Y + dot (cis t) (H - endPoint z q)

theorem witness_short_arc {z q l r t : ℝ} {X Y H : ℂ} (hz : z ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc l r) (hlen : r-l < Real.pi)
    (hl : radius z ≤ witness z q l X Y H) (hr : radius z ≤ witness z q r X Y H) :
    radius z ≤ witness z q t X Y H := by
  let W := H - endPoint z q
  let A := legB z * dot (cis (-eta z)) X + legA z * dot (cis (theta z)) Y + W.re
  let B := legB z * dot (cis (-eta z)*Complex.I) X
    + legA z * dot (cis (theta z)*Complex.I) Y + W.im
  have he (s : ℝ) : witness z q s X Y H = A*Real.cos s+B*Real.sin s := by
    unfold witness xDir yDir A B
    rw [sub_eq_add_neg, dot_cis_shift s (-eta z) X, dot_cis_shift s (theta z) Y,
      dot_cis s (H-endPoint z q)]
    dsimp only [W]
    ring
  rw [he] at hl hr ⊢
  exact harmonic_lower (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ht hlen hl hr

theorem projection_x_endpoint {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (q t : ℝ) :
    legB z * dot (xDir z t) (endPoint z q) = dot (cis t) (arcCenter z q) := by
  have hz₀ : 0 ≤ z := by linarith only [hz.1]
  have hz₁ : z ≤ 1 := by linarith only [hz.2]
  let a := legA z
  let b := legB z
  let x := xForAngle z q
  have ha := (show a^2 = 1-z from legA_sq hz₁)
  have hb := (show b^2 = z from legB_sq hz₀)
  have cs := theta_cos hz
  have sn := theta_sin hz
  simp only [xDir, dot_cis, arcCenter, endPoint, radius]
  rw [Real.cos_sub t (eta z), Real.sin_sub t (eta z)]
  simp only [eta, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, cs, sn]
  change b * ((b*x+a*b)*(Real.cos t*b+Real.sin t*a) +
      (-a*x+z)*(Real.sin t*b-Real.cos t*a)) = b*x*Real.cos t+z*Real.sin t
  have hreal : (b*x+a*b)*b-(-a*x+z)*a = x := by
    linear_combination x*ha + (x+a)*hb
  have himag : (b*x+a*b)*a+(-a*x+z)*b = b := by linear_combination b*ha
  linear_combination b*Real.cos t*hreal + b*Real.sin t*himag + Real.sin t*hb

private theorem arcPoint_projection (z q t : ℝ) :
    dot (cis t) (arcPoint z q t) = dot (cis t) (arcCenter z q) + radius z := by
  have he : arcPoint z q t = arcCenter z q + radius z • cis t := rfl
  rw [he, dot_add, dot_smul, dot_self, norm_cis, one_pow, mul_one]

private theorem contact_projection_first {z p q : ℝ} (hf : balanceEquation z p q = 0) :
    dot (cis p) (arcPoint z q p) = 0 := by
  rw [arcPoint_projection, dot_cis]
  change (legB z * xForAngle z q)*Real.cos p + z*Real.sin p + radius z = 0
  exact hf

private theorem contact_projection_last {z q : ℝ} (hc : 0 < Real.cos q) :
    dot (cis q) (firstCorner z q) = dot (cis q) (arcPoint z q q) := by
  have h := congrArg (dot (cis q)) (exit_tangent (z := z) hc)
  change dot (cis q) (firstCorner z q - arcPoint z q q) =
    dot (cis q) (exitLength z q • tangent q) at h
  rw [dot_sub, dot_smul, dot_cis q (tangent q), tangent_re, tangent_im] at h
  linear_combination h

theorem witness_hypotenuse_arc {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (q t : ℝ) :
    witness z q (Real.pi+t) (endPoint z q) 0 (endPoint z q - arcPoint z q t) = radius z := by
  unfold witness
  rw [projection_x_endpoint hz, show cis (Real.pi+t) = -cis t by rw [add_comm, cis_add_pi]]
  simp only [dot_zero, mul_zero, add_zero, sub_sub_cancel_left, dot_neg, neg_dot, neg_neg,
    arcPoint_projection]
  ring

private theorem radius_le_half {z : ℝ} (hz : z ∈ parameterBand) : radius z ≤ 1/2 := by
  have hab := legs_sq (show 0 ≤ z by linarith only [hz.1]) (show z ≤ 1 by linarith only [hz.2])
  unfold radius
  nlinarith only [hab, sq_nonneg (legA z - legB z)]

theorem witness_zero {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    witness z q 0 0 (endPoint z q) (endPoint z q) = radius z := by
  unfold witness
  rw [yDir_zero hz]
  simp only [dot_zero, mul_zero, zero_add, sub_self, add_zero]
  simp only [dot, endPoint, radius]
  have ha := legA_sq (show z ≤ 1 by linarith only [hz.2])
  linear_combination legA z * legB z * ha

private theorem witness_eta_left {z : ℝ} (hz : z ∈ parameterBand) {q : ℝ}
    (hV : legA z ≤ (endPoint z q).im) :
    radius z ≤ witness z q (eta z) 0 (endPoint z q) (endPoint z q) := by
  have hya : yDir z (eta z) = Complex.I := by
    unfold yDir eta
    rw [sub_add_cancel]
    apply Complex.ext <;> simp
  unfold witness
  rw [hya]
  have he : dot Complex.I (endPoint z q) = (endPoint z q).im := by simp [dot]
  simp only [dot_zero, mul_zero, zero_add, sub_self, add_zero, he]
  unfold radius
  have hlegs : legB z ≤ legA z := by linarith only [(legs_bounds hz).1, (legs_bounds hz).2.2.2]
  exact mul_le_mul_of_nonneg_left (hlegs.trans hV) (Real.sqrt_nonneg _)

theorem witness_all_endpoint {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (q t : ℝ) :
    witness z q t (endPoint z q) (endPoint z q) (endPoint z q) = dot (cis t) (endPoint z q) := by
  unfold witness
  simp only [sub_self, dot_zero, add_zero, ← smul_dot, ← add_dot, directions_balance hz]

private theorem witness_eta_right {z : ℝ} (hz : z ∈ parameterBand) {q : ℝ}
    (hV : legA z ≤ (endPoint z q).im) (hA : 0 ≤ (endPoint z q).re) :
    radius z ≤ witness z q (eta z) (endPoint z q) (endPoint z q) (endPoint z q) := by
  have hzi : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  rw [witness_all_endpoint hzi, dot_cis]
  simp only [eta, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, theta_sin hzi, theta_cos hzi]
  have hlegs : legB z ≤ legA z := by linarith only [(legs_bounds hz).1, (legs_bounds hz).2.2.2]
  unfold radius
  have ha : 0 ≤ legA z := Real.sqrt_nonneg _
  have hb : 0 ≤ legB z := Real.sqrt_nonneg _
  nlinarith only [mul_nonneg hA hb, mul_le_mul_of_nonneg_right (hlegs.trans hV) ha]

private theorem witness_half_pi_left {z : ℝ} (hz : z ∈ parameterBand) {q : ℝ}
    (hV : legA z ≤ (endPoint z q).im) :
    radius z ≤ witness z q (Real.pi/2) (endPoint z q) (endPoint z q) (endPoint z q) := by
  have hzi : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  rw [witness_all_endpoint hzi, dot_cis, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one, zero_add]
  linarith only [radius_le_half hz, (legs_bounds hz).1, hV]

private theorem witness_half_pi_right {z : ℝ} (hz : z ∈ parameterBand) {q : ℝ}
    (hV : legA z ≤ (endPoint z q).im) (hA : 0 ≤ (endPoint z q).re)
    (hs : Real.sin q < 0) (hc : 0 < Real.cos q) :
    radius z ≤ witness z q (Real.pi/2) (endPoint z q) (oppositeCorner z q) (endPoint z q) := by
  have hzi : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hT : halfTangent q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.le (by positivity)
  have hB : (firstCorner z q).im ≤ z := by
    change z+radius z*halfTangent q ≤ z
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (radius_pos hz).le hT)
  have hEq : witness z q (Real.pi/2) (endPoint z q) (oppositeCorner z q) (endPoint z q) =
      radius z * (endPoint z q).re + (endPoint z q).im - (legA z)^2*(firstCorner z q).im := by
    have hx : Real.pi/2 - eta z = theta z := by unfold eta; ring
    have hzero : (oppositeCorner z q).re = 0 := by
      simp [oppositeCorner, firstCorner]
    have hi : (oppositeCorner z q).im = (endPoint z q).im - (firstCorner z q).im := rfl
    have hsquare := legs_sq (show 0 ≤ z by linarith only [hz.1]) (show z ≤ 1 by linarith only [hz.2])
    unfold witness xDir yDir
    rw [hx, sub_self]
    simp only [dot_zero, add_zero, dot_cis, Real.sin_add, Real.cos_add, Real.sin_pi_div_two,
      Real.cos_pi_div_two, theta_sin hzi, theta_cos hzi, hzero, hi, zero_mul, zero_add, one_mul, mul_one, radius]
    linear_combination (endPoint z q).im * hsquare
  have hB' := mul_le_mul_of_nonneg_left hB (sq_nonneg (legA z))
  rw [legA_sq (show z ≤ 1 by linarith only [hz.2])] at hB'
  rw [hEq, legA_sq (show z ≤ 1 by linarith only [hz.2])]
  nlinarith only [hB', radius_le_half hz, (legs_bounds hz).1, hV,
    mul_nonneg (radius_pos hz).le hA, sq_nonneg (z-1/2)]

private theorem witness_pi_sub_theta {z q : ℝ}
    (hV : legA z ≤ (endPoint z q).im) (Y : ℂ)
    (hY : Y.re = 0) :
    radius z ≤ witness z q (Real.pi-theta z) (endPoint z q) Y (endPoint z q) := by
  have hx : Real.pi - theta z - eta z = Real.pi/2 := by unfold eta; ring
  unfold witness xDir yDir radius
  rw [hx, sub_add_cancel, sub_self]
  simp only [dot_zero, add_zero, dot_cis, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi, Real.sin_pi, hY, zero_mul, mul_zero, mul_one, zero_add, add_zero]
  rw [mul_comm (legA z) (legB z)]
  exact mul_le_mul_of_nonneg_left hV (Real.sqrt_nonneg _)

private theorem witness_arc_low {z p q : ℝ} (hz : z ∈ parameterBand)
    (hf : balanceEquation z p q = 0) :
    witness z q (Real.pi+p) (endPoint z q) 0 (endPoint z q) = radius z := by
  have hzi : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hc := contact_projection_first hf
  have he := witness_hypotenuse_arc hzi q p
  unfold witness at he ⊢
  simp only [dot_zero, mul_zero, add_zero, sub_self, sub_sub_cancel_left, add_comm Real.pi p,
    cis_add_pi, dot_neg, neg_dot, neg_neg, hc] at he ⊢
  exact he

theorem witness_arc_high {z q : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (hc : 0 < Real.cos q) :
    witness z q (Real.pi+q) (endPoint z q) 0 (oppositeCorner z q) = radius z := by
  have he := witness_hypotenuse_arc hz q q
  unfold witness at he ⊢
  simp only [dot_zero, mul_zero, add_zero, oppositeCorner, sub_sub_cancel_left,
    add_comm Real.pi q, cis_add_pi, dot_neg, neg_dot, neg_neg] at he ⊢
  rwa [contact_projection_last hc]

theorem witness_pi {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (q : ℝ) :
    witness z q Real.pi (endPoint z q) 0 (oppositeCorner z q) = radius z := by
  unfold witness
  rw [projection_x_endpoint hz, cis_pi, oppositeCorner, sub_sub_cancel_left]
  simp only [dot_zero, mul_zero, add_zero, dot_neg, dot_neg_one, firstCorner, endPoint, arcCenter]
  ring

def paired {K : Set ℂ} (D : ℂ) (w : ℂ) : Prop := w ∈ K ∧ D-w ∈ K

theorem paired_reflect {K : Set ℂ} {D w : ℂ} (hw : paired (K := K) D w) :
    paired (K := K) D (D-w) :=
  ⟨hw.2, by simpa only [sub_sub_cancel] using hw.1⟩

theorem witness_le_supportCost {z q : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) {K : Set ℂ}
    (hK : IsCompact K) {X Y H : ℂ} (hX : paired (K := K) (endPoint z q) X)
    (hY : paired (K := K) (endPoint z q) Y) (hH : paired (K := K) (endPoint z q) H) (t : ℝ) :
    witness z q t X Y H ≤ supportCost (legA z) (legB z) K (cis t) ∧
      witness z q t X Y H ≤ supportCost (legA z) (legB z) K (-cis t) := by
  have ha : 0 ≤ legA z := Real.sqrt_nonneg _
  have hb : 0 ≤ legB z := Real.sqrt_nonneg _
  have hbal := congrArg (fun n => dot n (endPoint z q)) (directions_balance hz t)
  change dot (legB z • xDir z t + legA z • yDir z t) (endPoint z q) =
    dot (cis t) (endPoint z q) at hbal
  rw [add_dot, smul_dot, smul_dot] at hbal
  change _ ∧ _
  constructor
  · unfold supportCost
    rw [firstNormal_eq_neg_xDir hz, secondNormal_eq_neg_yDir hz]
    have he : witness z q t X Y H =
        legB z * dot (-xDir z t) (endPoint z q-X)
        + legA z * dot (-yDir z t) (endPoint z q-Y) + dot (cis t) H := by
      unfold witness
      simp only [dot_neg, neg_dot, dot_sub]
      linarith only [hbal]
    rw [he]
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (dot_le_support hK hX.2 _) hb)
        (mul_le_mul_of_nonneg_left (dot_le_support hK hY.2 _) ha))
      (dot_le_support hK hH.1 _)
  · unfold supportCost
    rw [mul_neg, mul_neg, firstNormal_eq_neg_xDir hz, secondNormal_eq_neg_yDir hz, neg_neg, neg_neg]
    have he : witness z q t X Y H =
        legB z * dot (xDir z t) X + legA z * dot (yDir z t) Y + dot (-cis t) (endPoint z q-H) := by
      unfold witness
      simp only [dot_neg, neg_dot, dot_sub]
      ring
    rw [he]
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (dot_le_support hK hX.1 _) hb)
        (mul_le_mul_of_nonneg_left (dot_le_support hK hY.1 _) ha))
      (dot_le_support hK hH.2 _)

private theorem witnesses_exist {z p q t : ℝ} (hz : z ∈ parameterBand) (ht : t ∈ Icc 0 Real.pi)
    (hs : (p,q) ∈ angleSector z) (hf : balanceEquation z p q = 0) :
    ∃ X Y H : ℂ, paired (K := range (fiveLinePath z p q)) (endPoint z q) X ∧
      paired (K := range (fiveLinePath z p q)) (endPoint z q) Y ∧
      paired (K := range (fiveLinePath z p q)) (endPoint z q) H ∧ radius z ≤ witness z q t X Y H := by
  have hzi : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  let D := endPoint z q
  let C := oppositeCorner z q
  have hV := endpoint_im_ge hz hs hf
  have hA := (endpoint_re_pos hz hs hf).le
  obtain ⟨hp,hq⟩ := sector_angle_mem hz hs
  have hc := cos_pos_of_sector_angle hq
  have hsin := (sector_sin_bounds hz hs).2.2
  have hpq : p ≤ q := hs.2.1
  have hslot : -theta z ≤ p := hs.1
  have hth := theta_mem hzi
  have hη : 0 < eta z ∧ eta z < Real.pi/2 := by unfold eta; exact ⟨sub_pos.mpr hth.2, sub_lt_self _ hth.1⟩
  have hC : C.re = 0 := by simp [C, oppositeCorner, firstCorner]
  have h0 := supportPoints_mem_path (z := z) (p := p) (q := q)
    (Or.inl (by simp) : (0 : ℂ) ∈ supportPoints z p q)
  have hD := supportPoints_mem_path (z := z) (p := p) (q := q)
    (Or.inl (by simp [D]) : D ∈ supportPoints z p q)
  have hC' := supportPoints_mem_path (z := z) (p := p) (q := q)
    (Or.inl (by simp [C]) : C ∈ supportPoints z p q)
  have hπ := Real.pi_pos
  by_cases h₁ : t ≤ eta z
  · exact ⟨0, D, D, h0, hD, hD, witness_short_arc hzi ⟨ht.1,h₁⟩
      (by linarith only [hη.2, hπ]) (witness_zero hzi q).ge (witness_eta_left hz hV)⟩
  by_cases h₂ : t ≤ Real.pi/2
  · exact ⟨D, D, D, hD, hD, hD, witness_short_arc hzi ⟨(not_le.mp h₁).le,h₂⟩
      (by linarith only [hη.1, hπ]) (witness_eta_right hz hV hA) (witness_half_pi_left hz hV)⟩
  by_cases h₃ : t ≤ Real.pi-theta z
  · exact ⟨D, C, D, hD, hC', hD, witness_short_arc hzi ⟨(not_le.mp h₂).le,h₃⟩
      (by linarith only [hth.1,hπ]) (witness_half_pi_right hz hV hA hsin hc)
      (witness_pi_sub_theta hV C hC)⟩
  by_cases h₄ : t ≤ Real.pi+p
  · exact ⟨D, 0, D, hD, h0, hD, witness_short_arc hzi ⟨(not_le.mp h₃).le,h₄⟩
      (by linarith only [hth.2,hp.2,hπ]) (witness_pi_sub_theta hV 0 rfl)
      (witness_arc_low hz hf).ge⟩
  by_cases h₅ : t ≤ Real.pi+q
  · have ht' : t-Real.pi ∈ Icc p q := ⟨by linarith only [not_le.mp h₄], by linarith only [h₅]⟩
    have hP := supportPoints_mem_path (z := z) (p := p) (q := q)
      (Or.inr ⟨t-Real.pi, ht', rfl⟩ : arcPoint z q (t-Real.pi) ∈ supportPoints z p q)
    refine ⟨D, 0, D-arcPoint z q (t-Real.pi), hD, h0, paired_reflect hP, ?_⟩
    have he := witness_hypotenuse_arc hzi q (t-Real.pi)
    rw [show Real.pi+(t-Real.pi) = t by ring] at he
    exact he.ge
  · exact ⟨D, 0, C, hD, h0, hC', witness_short_arc hzi ⟨(not_le.mp h₅).le,ht.2⟩
      (by linarith only [hq.1,hπ]) (witness_arc_high hzi hc).ge (witness_pi hzi q).ge⟩

/-- The atlas construction escapes every positively oriented placement. -/
theorem fiveLinePath_escapes {z p q : ℝ} (hz : z ∈ parameterBand) (hs : (p,q) ∈ angleSector z)
    (hf : balanceEquation z p q = 0) : EscapesAt z (fiveLinePath z p q).toContinuousMap := by
  have hzi : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  rw [escapesAt_iff_supportCost (show 0 < z by linarith only [hz.1]) (show z < 1 by linarith only [hz.2])]
  intro n hn
  let K := range (fiveLinePath z p q)
  have hK : IsCompact K := isCompact_range (fiveLinePath z p q).continuous
  change radius z ≤ supportCost (legA z) (legB z) K n
  obtain ⟨t, ht, he⟩ := Complex.norm_eq_one_iff'.1 hn
  change cis t = n at he
  rcases le_or_gt 0 t with ht₀ | ht₀
  · obtain ⟨X,Y,H,hX,hY,hH,hw⟩ := witnesses_exist hz ⟨ht₀,ht.2⟩ hs hf
    rw [← he]
    exact hw.trans (witness_le_supportCost hzi hK hX hY hH t).1
  · have ht' : t+Real.pi ∈ Icc 0 Real.pi := ⟨by linarith only [ht.1], by linarith only [ht₀]⟩
    obtain ⟨X,Y,H,hX,hY,hH,hw⟩ := witnesses_exist hz ht' hs hf
    rw [← he, ← neg_neg (cis t), ← cis_add_pi]
    exact hw.trans (witness_le_supportCost hzi hK hX hY hH (t+Real.pi)).2

theorem candidate_escapes (z : Icc e27 S29.e28) : EscapesAt z (candidate z) :=
  fiveLinePath_escapes (e27_e28_subset_parameterBand z.2) (branchAngles_spec z).1
    (congrArg Prod.snd (branchAngles_spec z).2)

theorem upper_bound (z : Icc e27 S29.e28) :
    optimum z ≤ ENNReal.ofReal (atlasLength z (branchAngles z).1 (branchAngles z).2) := by
  rw [← length_candidate]
  apply sInf_le
  exact ⟨candidate z, candidate_escapes z, candidate_rectifiable z, rfl⟩

end Bellman.SO2.S28
