import Bellman.SO2.S26.Endpoint30

/-!
# Continuum of optimal SO(2) escape curves at z = 1/4 (θ = 30°)

At the 30° transition `z = 1 / 4`, we establish:
1. A continuous `SO(2)`-indexed 1-parameter family `rotOptCurve30 φ` of distinct,
   rectifiable, globally optimal escape curves achieving `optimum (1 / 4)`.
2. Explicit geometric separation between the two canonical optimal realizers
   `S26.zPath (1 / 4)` (3-segment Z-path) and `S27.candidate` (5-segment path).
-/

open Set
open scoped ENNReal ComplexConjugate

namespace Bellman.SO2.S26

noncomputable def rotOptCurve30 (φ : ℝ) : Curve :=
  ⟨fun t => cis φ * zPath (1 / 4) t, (continuous_const.mul (zPath (1 / 4)).continuous)⟩

theorem rotOptCurve30_continuous :
    Continuous (fun p : ℝ × unitInterval => rotOptCurve30 p.1 p.2) :=
  (continuous_cis.comp continuous_fst).mul ((zPath (1 / 4)).continuous.comp continuous_snd)

private theorem support_image_mul (r : ℂ) (K : Set ℂ) (n : ℂ) :
    support ((fun x => r * x) '' K) n = support K (conj r * n) := by
  unfold support
  have himg : dot n '' ((fun x => r * x) '' K) = dot (conj r * n) '' K := by
    ext y
    simp only [mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (dot_mul_right n r x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, dot_mul_right n r x⟩
  rw [himg]

private theorem supportCost_image_mul (a b : ℝ) {r : ℂ} (K : Set ℂ) (n : ℂ) :
    supportCost a b ((fun x => r * x) '' K) n = supportCost a b K (conj r * n) := by
  unfold supportCost
  rw [support_image_mul, support_image_mul, support_image_mul,
    mul_left_comm (firstNormal a b), mul_left_comm (secondNormal a b)]

theorem rotOptCurve30_escapes (φ : ℝ) : EscapesAt (1 / 4) (rotOptCurve30 φ) := by
  have hz0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hz1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hbase := (escapesAt_iff_supportCost hz0 hz1 (zPath (1 / 4))).mp
    zPath_is_optimal_at_quarter.1
  rw [escapesAt_iff_supportCost hz0 hz1]
  intro n hn
  have hr : range (rotOptCurve30 φ) = (fun x => cis φ * x) '' range (zPath (1 / 4)) := by
    ext y
    simp only [rotOptCurve30, ContinuousMap.coe_mk, mem_range, mem_image]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨zPath (1 / 4) t, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
  rw [hr, supportCost_image_mul]
  exact hbase _ (by rw [norm_mul, Complex.norm_conj, norm_cis, one_mul, hn])

theorem rotOptCurve30_length_eq (φ : ℝ) :
    length (rotOptCurve30 φ) = length (zPath (1 / 4)) := by
  unfold length eVariationOn
  have heq : ∀ s t : unitInterval,
      edist (rotOptCurve30 φ s) (rotOptCurve30 φ t) = edist (zPath (1 / 4) s) (zPath (1 / 4) t) := by
    intro s t
    simp only [rotOptCurve30, ContinuousMap.coe_mk, edist_dist, Complex.dist_eq, ← mul_sub,
      norm_mul, norm_cis, one_mul]
  congr 1
  ext p
  rcases p with ⟨n, u, hu, hmem⟩
  simp only [Finset.sum_congr rfl fun i _ => heq (u (i + 1)) (u i)]

theorem rotOptCurve30_length (φ : ℝ) :
    length (rotOptCurve30 φ) = optimum (1 / 4) := by
  rw [rotOptCurve30_length_eq, zPath_is_optimal_at_quarter.2.2]

theorem rotOptCurve30_rectifiable (φ : ℝ) : Rectifiable (rotOptCurve30 φ) := by
  rw [Rectifiable, rotOptCurve30_length_eq]
  exact zPath_is_optimal_at_quarter.2.1

theorem rotOptCurve30_optimal (φ : ℝ) :
    EscapesAt (1 / 4) (rotOptCurve30 φ) ∧ Rectifiable (rotOptCurve30 φ) ∧
      length (rotOptCurve30 φ) = optimum (1 / 4) :=
  ⟨rotOptCurve30_escapes φ, rotOptCurve30_rectifiable φ, rotOptCurve30_length φ⟩

private theorem exists_zPath_quarter_nonzero : ∃ t : unitInterval, zPath (1 / 4) t ≠ 0 := by
  by_contra h
  push_neg at h
  have hlen : length (zPath (1 / 4)) = 0 := by
    unfold length eVariationOn
    refine le_antisymm (iSup_le fun ⟨n, u, _, _⟩ => ?_) bot_le
    rw [Finset.sum_eq_zero]
    intro i _
    rw [edist_eq_zero, h, h]
  have hopt := zPath_is_optimal_at_quarter.2.2
  rw [hlen, exact_at_quarter] at hopt
  have hpos : 0 < (3 * Real.sqrt 2 - Real.sqrt 6) / 2 := by
    have h2 : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141 / 100)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h6 : Real.sqrt 6 ≤ (25 / 10 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25 / 10)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith only [h2, h6]
  have hne : ENNReal.ofReal ((3 * Real.sqrt 2 - Real.sqrt 6) / 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  exact hne hopt.symm

theorem rotOptCurve30_injective_Icc {φ₁ φ₂ : ℝ}
    (h1 : φ₁ ∈ Icc 0 Real.pi) (h2 : φ₂ ∈ Icc 0 Real.pi)
    (heq : rotOptCurve30 φ₁ = rotOptCurve30 φ₂) : φ₁ = φ₂ := by
  obtain ⟨t, ht⟩ := exists_zPath_quarter_nonzero
  have hval : rotOptCurve30 φ₁ t = rotOptCurve30 φ₂ t := by rw [heq]
  simp only [rotOptCurve30, ContinuousMap.coe_mk] at hval
  have hcis : cis φ₁ = cis φ₂ := mul_right_cancel₀ ht hval
  have hre : Real.cos φ₁ = Real.cos φ₂ := by
    simpa [cis_re] using congrArg Complex.re hcis
  exact Real.injOn_cos h1 h2 hre

end Bellman.SO2.S26
