import Bellman.SO2.Parallelogram
import Bellman.SO2.S26.ZPath

/-!
# S26 upper bound for the original escape predicate

Uses `frameCost_le_of_sideParallel` on the parallelogram `{0, V, D - V, D}`
for `z ∈ [1 / 5, 1 / 4]` (which covers `[e₂₅, 1 / 4]`), reducing all-orientation
escape to the six side-parallel orientations of `V` and `D - V`.
-/

open scoped ENNReal ComplexConjugate

namespace Bellman.SO2.S26

private theorem is_axis_of_im_zero {p : ℂ} (hp : ‖p‖ = 1) (hi : p.im = 0) :
    p = 1 ∨ p = -1 := by
  have hs : p.re * p.re = 1 := by
    have h := Complex.sq_norm p
    rw [hp, Complex.normSq_apply, hi] at h
    linarith only [h]
  have hf : (p.re - 1) * (p.re + 1) = 0 := by nlinarith only [hs]
  rcases mul_eq_zero.mp hf with hr | hr
  · left; apply Complex.ext <;> simp [sub_eq_zero.mp hr, hi]
  · right; apply Complex.ext
    · simp; linarith only [hr]
    · simp [hi]

private theorem is_side_of_im_zero {p d : ℂ} (hp : ‖p‖ = 1) (hd : ‖d‖ = 1)
    (hi : (conj d * p).im = 0) : p = d ∨ p = -d := by
  have h := is_axis_of_im_zero (by rw [norm_mul, Complex.norm_conj, hd, hp, one_mul]) hi
  have hd' := unit_mul_conj hd
  rcases h with h | h
  · left
    calc
      p = d * (conj d * p) := by rw [← mul_assoc, hd', one_mul]
      _ = d := by rw [h, mul_one]
  · right
    calc
      p = d * (conj d * p) := by rw [← mul_assoc, hd', one_mul]
      _ = -d := by rw [h, mul_neg, mul_one]

private theorem sideParallel_unit {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) {p : ℂ}
    (hp : ‖p‖ = 1) (h : SideParallel (legA z) (legB z) p) :
    (p = 1 ∨ p = -1) ∨ (p = Complex.I ∨ p = -Complex.I) ∨
      (p = diag z ∨ p = -diag z) := by
  rcases h with hr | hi | hd
  · refine Or.inr (Or.inl (is_side_of_im_zero hp Complex.norm_I ?_))
    simp [Complex.mul_im, hr]
  · exact Or.inl (is_axis_of_im_zero hp hi)
  · refine Or.inr (Or.inr (is_side_of_im_zero hp (norm_diag hz0 hz1) ?_))
    change legB z * p.re + legA z * p.im = 0 at hd
    simp [diag, Complex.mul_im]
    linarith only [hd]

private theorem sideParallel_smul_iff {a b c : ℝ} (hc : c ≠ 0) (p : ℂ) :
    SideParallel a b (c • p) ↔ SideParallel a b p := by
  simp only [SideParallel, Complex.smul_re, Complex.smul_im, dot_smul, smul_eq_mul,
    mul_eq_zero, hc, false_or]

private theorem ge_re (z : ℝ) (p : ℂ) :
    legB z * p.re ≤ frameCost (legA z) (legB z) p :=
  (le_abs_self _).trans (frameCost_ge_re (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) _)

private theorem ge_neg_im (z : ℝ) (p : ℂ) :
    -(legA z * p.im) ≤ frameCost (legA z) (legB z) p :=
  (neg_le_abs _).trans (frameCost_ge_im (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) _)

private theorem ge_im (z : ℝ) (p : ℂ) :
    legA z * p.im ≤ frameCost (legA z) (legB z) p :=
  (le_abs_self _).trans (frameCost_ge_im (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) _)

private theorem ge_diag (z : ℝ) (p : ℂ) :
    dot (normal (legA z) (legB z)) p ≤ frameCost (legA z) (legB z) p :=
  (le_abs_self _).trans (frameCost_ge_normal (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) _)

private theorem ge_neg_diag (z : ℝ) (p : ℂ) :
    -dot (normal (legA z) (legB z)) p ≤ frameCost (legA z) (legB z) p :=
  (neg_le_abs _).trans (frameCost_ge_normal (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) _)

private theorem frameCost_one {a b : ℝ} (_ : 0 ≤ a) (hb : 0 ≤ b) :
    frameCost a b 1 = b := by
  simp [frameCost, dot, normal, abs_of_nonneg hb]

private theorem frameCost_I {a b : ℝ} (ha : 0 ≤ a) (_ : 0 ≤ b) :
    frameCost a b Complex.I = a := by
  simp [frameCost, dot, normal, abs_of_nonneg ha]

private theorem frameCost_diag {z : ℝ} (_ : 0 ≤ z) (_ : z ≤ 1) :
    frameCost (legA z) (legB z) (diag z) = legA z * legB z := by
  have ha : 0 ≤ legA z := Real.sqrt_nonneg _
  have hb : 0 ≤ legB z := Real.sqrt_nonneg _
  simp only [frameCost, diag, dot, normal, abs_neg, abs_of_nonneg ha, abs_of_nonneg hb]
  have hzero : legB z * (-legA z) + legA z * legB z = 0 := by ring
  rw [hzero, abs_zero, add_zero]
  ring

private theorem A0_le_quarter {z : ℝ} (hz0 : 1 / 5 ≤ z) (hz1 : z ≤ 1 / 4)
    {y : ℝ} (_ : 0 ≤ y) (hy1 : y ≤ 3 / 8) : A0 z y ≤ 1 / 4 := by
  have ha := (legA_mem_slab hz0 hz1).1
  have hd : 0 ≤ d z := (d_pos (by linarith only [hz0]) (by linarith only [hz1])).le
  have hd_hi : d z ≤ 27 / 200 := by unfold d; linarith only [ha]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
  change Real.sqrt (z * y ^ 2 + d z ^ 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2
  rw [Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (sq_le_sq₀ (by assumption) (by norm_num) |>.mpr hy1)
    (show (0 : ℝ) ≤ z by linarith only [hz0]), sq_le_sq₀ hd (by norm_num) |>.mpr hd_hi]

private theorem case_second_parallel {z : ℝ} (hz0 : 1 / 5 ≤ z) (hz1 : z ≤ 1 / 4)
    {y : ℝ} (hy0 : 1 / 4 ≤ y) (hy1 : y ≤ 3 / 8)
    (r : ℂ) (hr : ‖r‖ = 1)
    (hs : SideParallel (legA z) (legB z) (r * secondVertex z y)) :
    legA z * legB z ≤
      frameCost (legA z) (legB z) (r * vertexV z y) +
        frameCost (legA z) (legB z) (r * secondVertex z y) := by
  have hzpos : 0 < z := by linarith only [hz0]
  have hzle : z ≤ 1 := by linarith only [hz1]
  have ha : 0 < legA z := legA_pos (by linarith only [hz1])
  have hb : 0 < legB z := legB_pos hzpos
  have hc : 0 < legA z * (1 - y) := mul_pos ha (by linarith only [hy1])
  rw [secondVertex_eq_smul_diag hzpos.le hzle y, mul_smul_comm,
    sideParallel_smul_iff hc.ne'] at hs
  let p := r * diag z
  have hp : ‖p‖ = 1 := by simp [p, norm_mul, hr, norm_diag hzpos.le hzle]
  have hdiag_conj : diag z * conj (diag z) = 1 := unit_mul_conj (norm_diag hzpos.le hzle)
  have hru : r * vertexV z y = p * ⟨d z, -(legB z * y)⟩ := by
    rw [vertexV_eq_mul_diag hzpos.le hzle y]
    dsimp [p]
    ring
  have hrv : r * secondVertex z y = (legA z * (1 - y)) • p := by
    rw [secondVertex_eq_smul_diag hzpos.le hzle y, mul_smul_comm]
  have check_pos : ∀ s : ℂ, ‖s‖ = 1 →
      (s = 1 ∨ s = Complex.I ∨ s = diag z) →
      legA z * legB z ≤
        frameCost (legA z) (legB z) (s * ⟨d z, -(legB z * y)⟩) +
          frameCost (legA z) (legB z) ((legA z * (1 - y)) • s) := by
    intro s _ hs0
    rcases hs0 with rfl | rfl | rfl
    · rw [one_mul, frameCost_smul _ _ hc.le, frameCost_one ha.le hb.le]
      have h1 := ge_neg_im z ⟨d z, -(legB z * y)⟩
      simp only at h1
      nlinarith only [h1]
    · rw [frameCost_smul _ _ hc.le, frameCost_I ha.le hb.le]
      have hpos1 : 0 ≤ frameCost (legA z) (legB z) (Complex.I * ⟨d z, -(legB z * y)⟩) := by
        unfold frameCost; positivity
      have ha_lo := (legA_mem_slab hz0 hz1).1
      have ha2 : legA z ^ 2 = 1 - z := legA_sq hzle
      have hb2 : legB z ^ 2 = z := legB_sq hzpos.le
      have h1y : (5 / 8 : ℝ) ≤ 1 - y := by linarith only [hy1]
      have h_num : z ≤ (legA z * (1 - y)) ^ 2 := by
        have h_prod : (173 / 200 : ℝ) * (5 / 8) ≤ legA z * (1 - y) := by
          nlinarith only [ha_lo, h1y]
        have h_sq : ((173 / 200 : ℝ) * (5 / 8)) ^ 2 ≤ (legA z * (1 - y)) ^ 2 := by
          nlinarith only [h_prod]
        linarith only [h_sq, hz1]
      have hsq : (legA z * legB z) ^ 2 ≤ (legA z * (1 - y) * legA z) ^ 2 := by
        rw [mul_pow, mul_pow, ha2, hb2]
        nlinarith only [h_num, ha2, hzpos]
      have hle : legA z * legB z ≤ legA z * (1 - y) * legA z :=
        (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
      linarith only [hpos1, hle]
    · have hdm : diag z * ⟨d z, -(legB z * y)⟩ = vertexV z y := by
        rw [vertexV_eq_mul_diag hzpos.le hzle y, mul_comm]
      have hdv : (legA z * (1 - y)) • diag z = secondVertex z y :=
        (secondVertex_eq_smul_diag hzpos.le hzle y).symm
      rw [hdm, hdv]
      have hV : -(legB z * (vertexV z y).re) + legA z * (vertexV z y).im +
          dot (normal (legA z) (legB z)) (vertexV z y) ≤
          2 * frameCost (legA z) (legB z) (vertexV z y) := by
        unfold frameCost
        have h1 : -(vertexV z y).re ≤ |(vertexV z y).re| := neg_le_abs _
        have h2 : (vertexV z y).im ≤ |(vertexV z y).im| := le_abs_self _
        have h3 : dot (normal (legA z) (legB z)) (vertexV z y) ≤
            |dot (normal (legA z) (legB z)) (vertexV z y)| := le_abs_self _
        nlinarith only [h1, h2, h3, ha, hb]
      have hS : -(legB z * (secondVertex z y).re) + legA z * (secondVertex z y).im ≤
          2 * frameCost (legA z) (legB z) (secondVertex z y) := by
        unfold frameCost
        have h1 : -(secondVertex z y).re ≤ |(secondVertex z y).re| := neg_le_abs _
        have h2 : (secondVertex z y).im ≤ |(secondVertex z y).im| := le_abs_self _
        have h3 : 0 ≤ |dot (normal (legA z) (legB z)) (secondVertex z y)| := abs_nonneg _
        nlinarith only [h1, h2, h3, ha, hb]
      have hD_re : (vertexV z y).re + (secondVertex z y).re = y - legA z := by
        change (vertexV z y + (endpointD z y - vertexV z y)).re = y - legA z
        rw [add_sub_cancel]
        rfl
      have hD_im : (vertexV z y).im + (secondVertex z y).im = legB z := by
        change (vertexV z y + (endpointD z y - vertexV z y)).im = legB z
        rw [add_sub_cancel]
        rfl
      have hNV := dot_normal_vertexV hzpos.le hzle y
      have hsum : -(legB z * (vertexV z y).re) + legA z * (vertexV z y).im +
          dot (normal (legA z) (legB z)) (vertexV z y) +
          (-(legB z * (secondVertex z y).re) + legA z * (secondVertex z y).im) =
          2 * (legA z * legB z) := by
        rw [hNV]
        linear_combination -legB z * hD_re + legA z * hD_im
      linarith only [hV, hS, hsum]
  rcases sideParallel_unit hzpos.le hzle hp hs with (h | h) | (h | h) | (h | h)
  · rw [hru, hrv, h]; exact check_pos 1 (by simp) (Or.inl rfl)
  · have hneg : -(r * vertexV z y) = (-p) * ⟨d z, -(legB z * y)⟩ := by rw [hru]; ring
    have hneg2 : -(r * secondVertex z y) = (legA z * (1 - y)) • (-p) := by rw [hrv, smul_neg]
    rw [← frameCost_neg _ _ (r * vertexV z y), ← frameCost_neg _ _ (r * secondVertex z y),
      hneg, hneg2, h, neg_neg]
    exact check_pos 1 (by simp) (Or.inl rfl)
  · rw [hru, hrv, h]; exact check_pos Complex.I Complex.norm_I (Or.inr (Or.inl rfl))
  · have hneg : -(r * vertexV z y) = (-p) * ⟨d z, -(legB z * y)⟩ := by rw [hru]; ring
    have hneg2 : -(r * secondVertex z y) = (legA z * (1 - y)) • (-p) := by rw [hrv, smul_neg]
    rw [← frameCost_neg _ _ (r * vertexV z y), ← frameCost_neg _ _ (r * secondVertex z y),
      hneg, hneg2, h, neg_neg]
    exact check_pos Complex.I Complex.norm_I (Or.inr (Or.inl rfl))
  · rw [hru, hrv, h]; exact check_pos (diag z) (norm_diag hzpos.le hzle) (Or.inr (Or.inr rfl))
  · have hneg : -(r * vertexV z y) = (-p) * ⟨d z, -(legB z * y)⟩ := by rw [hru]; ring
    have hneg2 : -(r * secondVertex z y) = (legA z * (1 - y)) • (-p) := by rw [hrv, smul_neg]
    rw [← frameCost_neg _ _ (r * vertexV z y), ← frameCost_neg _ _ (r * secondVertex z y),
      hneg, hneg2, h, neg_neg]
    exact check_pos (diag z) (norm_diag hzpos.le hzle) (Or.inr (Or.inr rfl))

private theorem case_first_parallel {z : ℝ} (hz0 : 1 / 5 ≤ z) (hz1 : z ≤ 1 / 4)
    {y : ℝ} (hy0 : 1 / 4 ≤ y) (hy1 : y ≤ 3 / 8)
    (r : ℂ) (hr : ‖r‖ = 1)
    (hs : SideParallel (legA z) (legB z) (r * vertexV z y)) :
    legA z * legB z ≤
      frameCost (legA z) (legB z) (r * vertexV z y) +
        frameCost (legA z) (legB z) (r * secondVertex z y) := by
  have hzpos : 0 < z := by linarith only [hz0]
  have hzle : z ≤ 1 := by linarith only [hz1]
  have ha : 0 < legA z := legA_pos (by linarith only [hz1])
  have hb : 0 < legB z := legB_pos hzpos
  have hA : 0 < A0 z y := A0_pos hzpos hzle y
  have hA_le : A0 z y ≤ 1 / 4 := A0_le_quarter hz0 hz1 (by linarith only [hy0]) hy1
  let p := (1 / A0 z y) • (r * vertexV z y)
  have hp : ‖p‖ = 1 := by
    dsimp [p]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hA), norm_mul, hr, one_mul,
      norm_vertexV hzpos.le hzle y, one_div_mul_cancel hA.ne']
  have hpar : SideParallel (legA z) (legB z) p :=
    (sideParallel_smul_iff (one_div_pos.mpr hA).ne' _).mpr hs
  have hru : r * vertexV z y = A0 z y • p := by
    dsimp [p]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel hA.ne', Complex.ofReal_one, one_mul]
  have hmul_w : ⟨d z, -(legB z * y)⟩ * ⟨d z, legB z * y⟩ = (A0 z y ^ 2 : ℂ) := by
    apply Complex.ext
    · rw [← Complex.ofReal_pow]
      simp only [Complex.mul_re, Complex.ofReal_re]
      rw [A0_sq hzpos.le]
      have hb2 := legB_sq hzpos.le
      nlinarith only [hb2]
    · rw [← Complex.ofReal_pow]
      simp only [Complex.mul_im, Complex.ofReal_im]
      ring
  have hrv : (A0 z y ^ 2 : ℂ) * (r * secondVertex z y) =
      (legA z * (1 - y) : ℝ) • (r * vertexV z y * ⟨d z, legB z * y⟩) := by
    rw [vertexV_eq_mul_diag hzpos.le hzle y, secondVertex_eq_smul_diag hzpos.le hzle y]
    simp only [Complex.real_smul]
    calc
      (A0 z y : ℂ) ^ 2 * (r * (↑(legA z * (1 - y)) * diag z))
        = ↑(legA z * (1 - y)) * (r * ((A0 z y ^ 2 : ℂ) * diag z)) := by ring
      _ = ↑(legA z * (1 - y)) * (r * ((⟨d z, -(legB z * y)⟩ * ⟨d z, legB z * y⟩) * diag z)) := by
          rw [hmul_w]
      _ = ↑(legA z * (1 - y)) * (r * (⟨d z, -(legB z * y)⟩ * diag z) * ⟨d z, legB z * y⟩) := by ring
  have hrv' : A0 z y • (r * secondVertex z y) =
      (legA z * (1 - y)) • (p * ⟨d z, legB z * y⟩) := by
    have hA_c : (A0 z y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    apply mul_left_cancel₀ hA_c
    have hlhs : (A0 z y : ℂ) * (A0 z y • (r * secondVertex z y)) =
        (A0 z y ^ 2 : ℂ) * (r * secondVertex z y) := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [hlhs, hrv, hru]
    simp only [Complex.real_smul]
    ring
  have h1y_nn : 0 ≤ 1 - y := by linarith only [hy1]
  suffices hscaled : legA z * legB z * A0 z y ≤
      A0 z y ^ 2 * frameCost (legA z) (legB z) p +
        legA z * (1 - y) * frameCost (legA z) (legB z) (p * ⟨d z, legB z * y⟩) by
    have hleft : frameCost (legA z) (legB z) (r * vertexV z y) =
        A0 z y * frameCost (legA z) (legB z) p := by
      rw [hru, frameCost_smul _ _ hA.le]
    have hright : A0 z y * frameCost (legA z) (legB z) (r * secondVertex z y) =
        legA z * (1 - y) * frameCost (legA z) (legB z) (p * ⟨d z, legB z * y⟩) := by
      rw [← frameCost_smul _ _ hA.le, hrv',
        frameCost_smul _ _ (mul_nonneg ha.le h1y_nn)]
    have hmul : legA z * legB z * A0 z y ≤
        A0 z y * (frameCost (legA z) (legB z) (r * vertexV z y) +
          frameCost (legA z) (legB z) (r * secondVertex z y)) := by
      rw [mul_add, hright, hleft]
      linarith only [hscaled]
    exact le_of_mul_le_mul_left (by linarith only [hmul]) hA
  have check_s : ∀ s : ℂ, ‖s‖ = 1 →
      (s = 1 ∨ s = Complex.I ∨ s = diag z) →
      legA z * legB z * A0 z y ≤
        A0 z y ^ 2 * frameCost (legA z) (legB z) s +
          legA z * (1 - y) * frameCost (legA z) (legB z) (s * ⟨d z, legB z * y⟩) := by
    intro s _ hs0
    rcases hs0 with rfl | rfl | rfl
    · rw [frameCost_one ha.le hb.le, one_mul]
      have h1 := ge_diag z ⟨d z, legB z * y⟩
      change legB z * d z + legA z * (legB z * y) ≤ _ at h1
      have h2 : legA z * A0 z y ≤ A0 z y ^ 2 + legA z * (1 - y) * (d z + legA z * y) := by
        have ha_lo := (legA_mem_slab hz0 hz1).1
        have ha_hi := (legA_mem_slab hz0 hz1).2
        have hd_lo : 21 / 200 ≤ d z := by unfold d; linarith only [ha_hi]
        have hterm : (173 / 200 : ℝ) * (5 / 8) * (21 / 200 + (173 / 200) * (1 / 4)) ≤
            legA z * (1 - y) * (d z + legA z * y) := by
          have h1y : 5 / 8 ≤ 1 - y := by linarith only [hy1]
          have h3 : 21 / 200 + (173 / 200) * (1 / 4) ≤ d z + legA z * y := by
            have hay : (173 / 200 : ℝ) * (1 / 4) ≤ legA z * y :=
              mul_le_mul ha_lo hy0 (by norm_num) (by linarith only [ha_lo])
            linarith only [hd_lo, hay]
          have h4 : (173 / 200 : ℝ) * (5 / 8) ≤ legA z * (1 - y) :=
            mul_le_mul ha_lo h1y (by norm_num) (by linarith only [ha_lo])
          exact mul_le_mul h4 h3 (by norm_num) (by positivity)
        have h_quad : 0 ≤ (1 / 4 - A0 z y) * (legA z - A0 z y - 1 / 4) := by
          refine mul_nonneg (sub_nonneg.mpr hA_le) ?_
          linarith only [ha_lo, hA_le]
        have h_diff : legA z * A0 z y - A0 z y ^ 2 ≤ 129 / 800 := by
          linarith only [h_quad, ha_hi]
        linarith only [hterm, h_diff]
      have hm1 := mul_le_mul_of_nonneg_left h2 hb.le
      have hm2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha.le h1y_nn)
      have hb1 : legB z ≤ 1 := by
        have : legB z ^ 2 ≤ 1 ^ 2 := by rw [legB_sq hzpos.le]; linarith only [hz1]
        nlinarith only [this, hb]
      have hA_sq_le : legB z * A0 z y ^ 2 ≤ A0 z y ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hb1
      have h_rhs_le : legB z * (legA z * (1 - y) * (d z + legA z * y)) ≤
          legA z * (1 - y) * (legB z * d z + legA z * (legB z * y)) := by
        have heq : legB z * (legA z * (1 - y) * (d z + legA z * y)) =
            legA z * (1 - y) * (legB z * d z + legA z * (legB z * y)) := by ring
        rw [heq]
      linarith only [hm1, hm2, hA_sq_le, h_rhs_le,
        show legB z * (legA z * A0 z y) = legA z * legB z * A0 z y by ring]
    · rw [frameCost_I ha.le hb.le]
      have h1 := ge_im z (Complex.I * ⟨d z, legB z * y⟩)
      simp only [Complex.I_mul_im] at h1
      have h2 : legB z * A0 z y ≤ A0 z y ^ 2 + legA z * (1 - y) * d z := by
        have ha_lo := (legA_mem_slab hz0 hz1).1
        have ha_hi := (legA_mem_slab hz0 hz1).2
        have hb2 : legB z ^ 2 = z := legB_sq hzpos.le
        have hsq : (legB z * A0 z y) ^ 2 ≤ (A0 z y ^ 2 + legA z * (1 - y) * d z) ^ 2 := by
          rw [mul_pow, hb2]
          set X := A0 z y ^ 2
          set c := legA z * (1 - y) * d z
          have hc_lo : (173 / 200 : ℝ) * (5 / 8) * d z ≤ c := by
            have h1y : 5 / 8 ≤ 1 - y := by linarith only [hy1]
            have hd_pos : 0 ≤ d z := (d_pos hzpos hzle).le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul ha_lo h1y (by norm_num) (by linarith only [ha_lo])) hd_pos
          have hmain : 0 ≤ (X + c - z / 2) ^ 2 + z * (c - z / 4) := by
            have hz_eq : z = 1 - legA z ^ 2 := by linarith only [legA_sq hzle]
            have hcz : 0 ≤ c - z / 4 := by
              have hd_pos : 0 ≤ d z := (d_pos hzpos hzle).le
              have h4 : (1 - legA z ^ 2) / 4 = d z * (1 + legA z) / 4 := by unfold d; ring
              rw [hz_eq, h4]
              have hgap : 0 ≤ (173 / 200) * (5 / 8) - (1 + legA z) / 4 := by
                linarith only [ha_hi]
              have hmul : 0 ≤ d z * ((173 / 200) * (5 / 8) - (1 + legA z) / 4) :=
                mul_nonneg hd_pos hgap
              linarith only [hc_lo, hmul]
            have hz_pos : 0 ≤ z := hzpos.le
            positivity
          linarith only [hmain]
        have hrhs : 0 ≤ A0 z y ^ 2 + legA z * (1 - y) * d z := by
          have hd_pos := (d_pos hzpos hzle).le
          positivity
        exact (sq_le_sq₀ (mul_nonneg hb.le hA.le) hrhs).mp hsq
      have hm1 := mul_le_mul_of_nonneg_left h2 ha.le
      have hm2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha.le h1y_nn)
      have ha1 : legA z * A0 z y ^ 2 ≤ A0 z y ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (legA_lt_one hzpos hzle).le
      have h_rhs_le : legA z * (legA z * (1 - y) * d z) =
          legA z * (1 - y) * (legA z * d z) := by ring
      linarith only [hm1, hm2, ha1, h_rhs_le,
        show legA z * (legB z * A0 z y) = legA z * legB z * A0 z y by ring]
    · rw [frameCost_diag hzpos.le hzle]
      have h1 := ge_neg_diag z (diag z * ⟨d z, legB z * y⟩)
      have hdot : -dot (normal (legA z) (legB z)) (diag z * ⟨d z, legB z * y⟩) = legB z * y := by
        simp only [dot, normal, diag, Complex.mul_re, Complex.mul_im]
        have hls := legs_sq hzpos.le hzle
        calc
          -(legB z * (-legA z * d z - legB z * (legB z * y)) +
              legA z * (-legA z * (legB z * y) + legB z * d z))
            = legB z * y * (legA z ^ 2 + legB z ^ 2) := by ring
          _ = legB z * y := by rw [hls, mul_one]
      rw [hdot] at h1
      have hA_bound : A0 z y ≤ A0 z y ^ 2 + (1 - y) * y := by
        have hA2 : A0 z y * (1 - A0 z y) ≤ 3 / 16 := by
          have h : (1 / 4 - A0 z y) * (3 / 4 - A0 z y) ≥ 0 := by
            have h34 : A0 z y ≤ 3 / 4 := by linarith only [hA_le]
            exact mul_nonneg (sub_nonneg.mpr hA_le) (sub_nonneg.mpr h34)
          linarith only [h]
        have hy_bound : (3 / 16 : ℝ) ≤ (1 - y) * y := by
          have h : (y - 1 / 4) * (3 / 4 - y) ≥ 0 := by
            exact mul_nonneg (sub_nonneg.mpr hy0) (by linarith only [hy1])
          linarith only [h]
        linarith only [hA2, hy_bound]
      have hm1 := mul_le_mul_of_nonneg_left hA_bound (mul_pos ha hb).le
      have hm2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha.le h1y_nn)
      have h_eq1 : legA z * legB z * (A0 z y ^ 2 + (1 - y) * y) =
          A0 z y ^ 2 * (legA z * legB z) + legA z * (1 - y) * (legB z * y) := by ring
      linarith only [hm1, hm2, h_eq1]
  rcases sideParallel_unit hzpos.le hzle hp hpar with (h | h) | (h | h) | (h | h)
  · rw [h]; exact check_s 1 (by simp) (Or.inl rfl)
  · rw [← frameCost_neg _ _ p, ← frameCost_neg _ _ (p * ⟨d z, legB z * y⟩), ← neg_mul, h, neg_neg]
    exact check_s 1 (by simp) (Or.inl rfl)
  · rw [h]; exact check_s Complex.I Complex.norm_I (Or.inr (Or.inl rfl))
  · rw [← frameCost_neg _ _ p, ← frameCost_neg _ _ (p * ⟨d z, legB z * y⟩), ← neg_mul, h, neg_neg]
    exact check_s Complex.I Complex.norm_I (Or.inr (Or.inl rfl))
  · rw [h]; exact check_s (diag z) (norm_diag hzpos.le hzle) (Or.inr (Or.inr rfl))
  · rw [← frameCost_neg _ _ p, ← frameCost_neg _ _ (p * ⟨d z, legB z * y⟩), ← neg_mul, h, neg_neg]
    exact check_s (diag z) (norm_diag hzpos.le hzle) (Or.inr (Or.inr rfl))

theorem zPath_escapes {z : ℝ} (hz0 : 1 / 5 ≤ z) (hz1 : z ≤ 1 / 4) : EscapesAt z (zPath z) := by
  have hzpos : 0 < z := by linarith only [hz0]
  have hzlt : z < 1 := by linarith only [hz1]
  have hy := yRoot_mem_slab hz0 hz1
  let a := legA z
  let b := legB z
  let u := vertexV z (yRoot z)
  let v := secondVertex z (yRoot z)
  let K := parallelogramVertices u v
  have hcost : ∀ r : ℂ, ‖r‖ = 1 → a * b ≤ frameCost a b (r * u) + frameCost a b (r * v) := by
    refine frameCost_le_of_sideParallel (legA_pos hzlt) (legB_pos hzpos) u v ?_
    intro r hr hs
    rcases hs with h1 | h2
    · exact case_first_parallel hz0 hz1 hy.1 hy.2 r hr h1
    · exact case_second_parallel hz0 hz1 hy.1 hy.2 r hr h2
  have hK : Escapes a b K := by
    apply (escapes_iff_placementCost (legA_pos hzlt) (legB_pos hzpos)
      (parallelogramVertices_compact _ _) (parallelogramVertices_nonempty _ _)).mpr
    intro r hr
    rw [placementCost_parallelogramVertices]
    exact hcost r hr
  intro r hr t
  obtain ⟨p, hp, hnot⟩ := hK r hr t
  have hsub : K ⊆ Set.range (zPath z) := by
    intro q hq
    simp only [K, parallelogramVertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    apply vertices_subset_zPath hzpos (by linarith only [hz1])
    rcases hq with rfl | rfl | rfl | rfl
    · simp
    · simp [u]
    · simp [v]
    · have huv : u + v = endpointD z (yRoot z) := by
        dsimp [u, v]
        unfold secondVertex
        abel
      rw [huv]
      simp
  exact ⟨p, hsub hp, hnot⟩

theorem upper_bound {z : ℝ} (hz0 : 1 / 5 ≤ z) (hz1 : z ≤ 1 / 4) :
    ∃ γ : Curve, EscapesAt z γ ∧ Rectifiable γ ∧
      length γ = ENNReal.ofReal (totalLength z) := by
  have hzpos : 0 < z := by linarith only [hz0]
  have hzlt : z < 3 / 4 := by linarith only [hz1]
  have h := length_zPath hzpos hzlt
  exact ⟨zPath z, zPath_escapes hz0 hz1, by rw [Rectifiable, h]; exact ENNReal.ofReal_ne_top, h⟩

end Bellman.SO2.S26
