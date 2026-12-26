import Bellman.SO2.Parallelogram
import Bellman.SO2.S29.ZPath

/-!
# S29 upper bound for the original escape predicate

Use the four vertices of the Z path. The support minimum reduces to the six
choices of generator and forest side, with opposite orientations identified.
-/

open scoped ENNReal ComplexConjugate

namespace Bellman.SO2.S29

private noncomputable def diagonal (z : ℝ) : ℂ := ⟨-legA z, legB z⟩

private theorem diagonal_norm {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : ‖diagonal z‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  change (-legA z) * (-legA z) + legB z * legB z = 1 ^ 2
  nlinarith only [legs_sq hz0 hz1]

private theorem is_axis_of_im_zero {p : ℂ} (hp : ‖p‖ = 1) (hi : p.im = 0) :
    p = 1 ∨ p = -1 := by
  have hs : p.re * p.re = 1 := by
    have h := Complex.sq_norm p
    rw [hp, Complex.normSq_apply, hi] at h
    linarith only [h]
  have hf : (p.re - 1) * (p.re + 1) = 0 := by nlinarith only [hs]
  rcases mul_eq_zero.mp hf with hr | hr
  · left
    apply Complex.ext
    · simpa using sub_eq_zero.mp hr
    · simpa using hi
  · right
    apply Complex.ext
    · simp
      linarith only [hr]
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
      (p = diagonal z ∨ p = -diagonal z) := by
  rcases h with hr | hi | hd
  · refine Or.inr (Or.inl (is_side_of_im_zero hp Complex.norm_I ?_))
    simp [Complex.mul_im, hr]
  · exact Or.inl (is_axis_of_im_zero hp hi)
  · refine Or.inr (Or.inr (is_side_of_im_zero hp (diagonal_norm hz0 hz1) ?_))
    change legB z * p.re + legA z * p.im = 0 at hd
    simp [diagonal, Complex.mul_im]
    linarith only [hd]

private theorem sideParallel_smul_iff {a b c : ℝ} (hc : c ≠ 0) (p : ℂ) :
    SideParallel a b (c • p) ↔ SideParallel a b p := by
  simp only [SideParallel, Complex.smul_re, Complex.smul_im, dot_smul, smul_eq_mul,
    mul_eq_zero, hc, false_or]

private noncomputable def rawCost (z : ℝ) (r : ℂ) : ℝ :=
  frameCost (legA z) (legB z) (r * rawFirst z) +
    frameCost (legA z) (legB z) (r * rawSecond z)

private theorem rawCost_neg (z : ℝ) (r : ℂ) : rawCost z (-r) = rawCost z r := by
  simp only [rawCost, neg_mul, frameCost_neg]

private theorem ge_re (z : ℝ) (p : ℂ) :
    legB z * p.re ≤ frameCost (legA z) (legB z) p :=
  (le_abs_self _).trans (frameCost_ge_re (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) _)

private theorem ge_im (z : ℝ) (p : ℂ) :
    legA z * p.im ≤ frameCost (legA z) (legB z) p :=
  (le_abs_self _).trans (frameCost_ge_im (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) _)

private theorem ge_neg_re (z : ℝ) (p : ℂ) :
    -(legB z * p.re) ≤ frameCost (legA z) (legB z) p :=
  (neg_le_abs _).trans (frameCost_ge_re (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) _)

private theorem ge_diag (z : ℝ) (p : ℂ) :
    dot (normal (legA z) (legB z)) p ≤ frameCost (legA z) (legB z) p :=
  (le_abs_self _).trans (frameCost_ge_normal (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) _)

private theorem first_aligned_horizontal {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    legB z * (7 + 20 * z) ≤ rawCost z 1 := by
  calc
    _ = legB z * (rawFirst z).re + dot (normal (legA z) (legB z)) (rawSecond z) := by
      rw [rawSecond_coords]
      change legB z * (7 + 20 * z) = legB z * Q z +
        (legB z * (18 * legB z^2) + legA z * (6 * legA z * legB z))
      rw [legB_sq hz0, show legA z * (6 * legA z * legB z) = 6 * legA z^2 * legB z by ring,
        legA_sq hz1]
      unfold Q
      ring
    _ ≤ rawCost z 1 := by
      simpa only [rawCost, one_mul] using add_le_add (ge_re z _) (ge_diag z _)

private theorem first_aligned_vertical {z : ℝ} (hz0 : 0 ≤ z) :
    legA z * (1 + 26 * z) ≤ rawCost z Complex.I := by
  calc
    _ = legA z * (Complex.I * rawFirst z).im + legA z * (Complex.I * rawSecond z).im := by
      rw [Complex.I_mul_im, Complex.I_mul_im, rawSecond_coords]
      change _ = legA z * Q z + legA z * (18 * legB z^2)
      rw [legB_sq hz0]
      unfold Q
      ring
    _ ≤ rawCost z Complex.I := add_le_add (ge_im z _) (ge_im z _)

private theorem first_aligned_diagonal {z : ℝ} (hz0 : 0 ≤ z) :
    legA z * legB z * (1 + 32 * z) ≤ rawCost z (diagonal z) := by
  calc
    _ = -(legB z * (diagonal z * rawFirst z).re) - legB z * (diagonal z * rawSecond z).re := by
      rw [rawSecond_coords, Complex.mul_re, Complex.mul_re]
      change _ = -(legB z * ((-legA z) * Q z - legB z * 0)) -
        legB z * ((-legA z) * (18 * legB z^2) - legB z * (6 * legA z * legB z))
      calc
        _ = legA z * legB z * (Q z + 24 * z) := by unfold Q; ring
        _ = legA z * legB z * (Q z + 24 * legB z^2) := by rw [legB_sq hz0]
        _ = _ := by ring
    _ ≤ rawCost z (diagonal z) := by
      simpa only [sub_eq_add_neg] using add_le_add (ge_neg_re z _) (ge_neg_re z _)

private theorem second_alignment {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) {r t : ℂ}
    (h : r * hypVector z = D z • t) :
    r * rawFirst z = D z • (t * conj (hypVector z)) ∧
      r * rawSecond z = (6 * legB z * D z) • t := by
  have he : hypVector z * conj (hypVector z) = (Q z : ℂ) := by
    rw [Complex.mul_conj, ← Complex.sq_norm, norm_hypVector hz0 hz1, D_sq hz0]
  constructor
  · calc
      r * rawFirst z = (r * hypVector z) * conj (hypVector z) := by
        rw [mul_assoc, he, rawFirst_as_real]
      _ = _ := by rw [h, smul_mul_assoc]
  · rw [rawSecond, mul_smul_comm, h, smul_smul]

private theorem second_aligned_horizontal {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) {r : ℂ}
    (h : r * hypVector z = D z • (1 : ℂ)) :
    9 * z * D z ≤ rawCost z r := by
  obtain ⟨hp, hs⟩ := second_alignment hz0 hz1 h
  calc
    _ = legB z * (r * rawFirst z).re + legB z * (r * rawSecond z).re := by
      rw [hp, hs]
      simp only [one_mul, Complex.smul_re, Complex.one_re, Complex.conj_re, smul_eq_mul, mul_one]
      change _ = legB z * (D z * (3 * legB z)) + legB z * (6 * legB z * D z)
      calc
        _ = 9 * legB z^2 * D z := by rw [legB_sq hz0]
        _ = _ := by ring
    _ ≤ rawCost z r := add_le_add (ge_re z _) (ge_re z _)

private theorem second_aligned_vertical {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) {r : ℂ}
    (h : r * hypVector z = D z • Complex.I) :
    10 * legA z * legB z * D z ≤ rawCost z r := by
  obtain ⟨hp, hs⟩ := second_alignment hz0 hz1 h
  calc
    _ = dot (normal (legA z) (legB z)) (r * rawFirst z) + legA z * (r * rawSecond z).im := by
      simp only [hp, hs, dot, normal, Complex.smul_re, Complex.smul_im, Complex.I_mul_re,
        Complex.I_mul_im, Complex.conj_im, Complex.conj_re, Complex.I_im, smul_eq_mul, mul_one]
      change _ = legB z * (D z * (-(-legA z))) + legA z * (D z * (3 * legB z)) +
        legA z * (6 * legB z * D z)
      ring
    _ ≤ rawCost z r := add_le_add (ge_diag z _) (ge_im z _)

private theorem second_aligned_diagonal {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) {r : ℂ}
    (h : r * hypVector z = D z • diagonal z) :
    legA z * Q z * D z ≤ rawCost z r := by
  obtain ⟨hp, hs⟩ := second_alignment hz0 hz1 h
  calc
    _ = legA z * (r * rawFirst z).im - legB z * (r * rawSecond z).re := by
      rw [hp, hs]
      simp only [Complex.smul_re, Complex.smul_im, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, smul_eq_mul]
      change _ = legA z * (D z * ((-legA z) * (-legA z) + legB z * (3 * legB z))) -
        legB z * ((6 * legB z * D z) * (-legA z))
      calc
        _ = legA z * ((1 - z) + 9 * z) * D z := by unfold Q; ring
        _ = legA z * (legA z^2 + 9 * legB z^2) * D z := by rw [legA_sq hz1, legB_sq hz0]
        _ = _ := by ring
    _ ≤ rawCost z r := by
      simpa only [sub_eq_add_neg] using add_le_add (ge_im z _) (ge_neg_re z _)

private theorem boundary_cost {z : ℝ} (hz0 : e28 ≤ z) (hz1 : z ≤ 1 / 2)
    (r : ℂ) (hr : ‖r‖ = 1)
    (hs : SideParallel (legA z) (legB z) (r * rawFirst z) ∨
      SideParallel (legA z) (legB z) (r * rawSecond z)) :
    legA z * Q z * D z ≤ rawCost z r := by
  have hlow : 3 / 8 ≤ z := e28_spec.1.1.trans hz0
  have hz : 0 ≤ z := by linarith only [hlow]
  have hzpos : 0 < z := by linarith only [hlow]
  have hzle : z ≤ 1 := by linarith only [hz1]
  rcases hs with h | h
  · rw [rawFirst_as_real, mul_comm r, ← Complex.real_smul, sideParallel_smul_iff (Q_pos hz).ne'] at h
    have hh := (first_horizontal hlow hz1).trans (first_aligned_horizontal hz hzle)
    have hv := (first_vertical hlow hz1).trans (first_aligned_vertical hz)
    have hd := (first_diagonal hz0).trans (first_aligned_diagonal hz)
    rcases sideParallel_unit hz hzle hr h with (h | h) | (h | h) | (h | h) <;>
      rw [h] <;> first | assumption | rwa [rawCost_neg]
  · rw [rawSecond, mul_smul_comm, sideParallel_smul_iff (by have := legB_pos hzpos; positivity)] at h
    let p := (1 / D z) • (r * hypVector z)
    have hp : ‖p‖ = 1 := by
      change ‖(1 / D z) • (r * hypVector z)‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos (D_pos hz)), norm_mul, hr,
        one_mul, norm_hypVector hz hzle, div_mul_cancel₀ _ (D_pos hz).ne']
    have hpar : SideParallel (legA z) (legB z) p :=
      (sideParallel_smul_iff (div_ne_zero one_ne_zero (D_pos hz).ne') _).mpr h
    have hp_eq : D z • p = r * hypVector z := by
      change D z • ((1 / D z) • _) = _
      rw [smul_smul, mul_div_cancel₀ _ (D_pos hz).ne', one_smul]
    rcases sideParallel_unit hz hzle hp hpar with (h | h) | (h | h) | (h | h)
    · exact (second_horizontal hlow hz1).trans (second_aligned_horizontal hz hzle (by rw [← hp_eq, h]))
    · rw [← rawCost_neg z r]
      exact (second_horizontal hlow hz1).trans (second_aligned_horizontal hz hzle
        (by rw [neg_mul, ← hp_eq, h, smul_neg, neg_neg]))
    · exact (second_vertical hlow hz1).trans (second_aligned_vertical hz hzle (by rw [← hp_eq, h]))
    · rw [← rawCost_neg z r]
      exact (second_vertical hlow hz1).trans (second_aligned_vertical hz hzle
        (by rw [neg_mul, ← hp_eq, h, smul_neg, neg_neg]))
    · exact second_aligned_diagonal hz hzle (by rw [← hp_eq, h])
    · rw [← rawCost_neg z r]
      exact second_aligned_diagonal hz hzle (by rw [neg_mul, ← hp_eq, h, smul_neg, neg_neg])

theorem zPath_escapes {z : ℝ} (hz0 : e28 ≤ z) (hz1 : z ≤ 1 / 2) : EscapesAt z (zPath z) := by
  have hlow : 3 / 8 ≤ z := e28_spec.1.1.trans hz0
  have hz : 0 < z := by linarith only [hlow]
  have hz' : z < 1 := by linarith only [hz1]
  let a := legA z
  let b := legB z
  let K := parallelogramVertices (firstVector z) (secondVector z)
  have hraw : ∀ r : ℂ, ‖r‖ = 1 → a * Q z * D z ≤ rawCost z r :=
    frameCost_le_of_sideParallel (legA_pos hz') (legB_pos hz) (rawFirst z) (rawSecond z)
      (boundary_cost hz0 hz1)
  have hK : Escapes a b K := by
    apply (escapes_iff_placementCost (legA_pos hz') (legB_pos hz)
      (parallelogramVertices_compact _ _) (parallelogramVertices_nonempty _ _)).mpr
    intro r hr
    change a * b ≤ placementCost a b (parallelogramVertices (firstVector z) (secondVector z)) r
    rw [placementCost_parallelogramVertices, firstVector, secondVector, mul_smul_comm,
      mul_smul_comm, frameCost_smul _ _ (pathScale_nonneg hz.le),
      frameCost_smul _ _ (pathScale_nonneg hz.le), ← mul_add]
    change a * b ≤ pathScale z * rawCost z r
    have he : pathScale z * (a * Q z * D z) = a * b := by
      unfold pathScale segmentLength
      dsimp [b]
      field_simp [(D_pos hz.le).ne', (Q_pos hz.le).ne']
      ring
    rw [← he]
    exact mul_le_mul_of_nonneg_left (hraw r hr) (pathScale_nonneg hz.le)
  intro r hr t
  obtain ⟨p, hp, hnot⟩ := hK r hr t
  exact ⟨p, vertices_subset_zPath z hp, hnot⟩

/-- The compatible three-segment path establishes the atlas upper bound on the closed S29 slab. -/
theorem upper_bound {z : ℝ} (hz0 : e28 ≤ z) (hz1 : z ≤ 1 / 2) :
    ∃ γ : Curve, EscapesAt z γ ∧ Rectifiable γ ∧
      length γ = ENNReal.ofReal (3 * Real.sqrt z / Real.sqrt (1 + 8 * z)) := by
  have hlow : 3 / 8 ≤ z := e28_spec.1.1.trans hz0
  have h := length_zPath (by linarith only [hlow]) (by linarith only [hz1])
  have hval : 3 * segmentLength z = 3 * Real.sqrt z / Real.sqrt (1 + 8 * z) := by
    unfold segmentLength legB D Q
    ring
  rw [hval] at h
  exact ⟨zPath z, zPath_escapes hz0 hz1, by rw [Rectifiable, h]; exact ENNReal.ofReal_ne_top, h⟩

end Bellman.SO2.S29
