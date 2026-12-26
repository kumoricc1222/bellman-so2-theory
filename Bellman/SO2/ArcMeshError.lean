import Bellman.SO2.ArcMesh

open scoped BigOperators

namespace Bellman.SO2.ArcMesh

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Shrink mesh weights to fit the closed boxes of a coarser angular
partition, then replace the fine directions by coarse representatives. -/
theorem rescale_error {ι : Type*} (s : Finset ι)
    (B D : V) (x y : ι → V) (w e : ι → ℝ) (τ ρ : ℝ)
    (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (he : ∀ i ∈ s, ‖x i - y i‖ ≤ e i) :
    ‖(B + τ • D + ∑ i ∈ s, w i • x i) -
      (B + (ρ * τ) • D + ∑ i ∈ s, (ρ * w i) • y i)‖ ≤
      (1 - ρ) * (τ * ‖D‖ + ∑ i ∈ s, w i * ‖x i‖) +
      ∑ i ∈ s, (ρ * w i) * e i := by
  have hρ' : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have decomp (i : ι) :
      w i • x i - (ρ * w i) • y i =
        ((1 - ρ) * w i) • x i + (ρ * w i) • (x i - y i) := by
    rw [smul_sub, sub_mul, one_mul, sub_smul]
    abel
  have hτeq : τ • D - (ρ * τ) • D = ((1 - ρ) * τ) • D := by
    rw [sub_mul, one_mul, sub_smul]
  have hdiff :
      (B + τ • D + ∑ i ∈ s, w i • x i) -
        (B + (ρ * τ) • D + ∑ i ∈ s, (ρ * w i) • y i) =
      (((1 - ρ) * τ) • D + ∑ i ∈ s, ((1 - ρ) * w i) • x i) +
        ∑ i ∈ s, (ρ * w i) • (x i - y i) := by
    rw [show (B + τ • D + ∑ i ∈ s, w i • x i) -
        (B + (ρ * τ) • D + ∑ i ∈ s, (ρ * w i) • y i) =
        (τ • D - (ρ * τ) • D) +
          ((∑ i ∈ s, w i • x i) - ∑ i ∈ s, (ρ * w i) • y i) by abel]
    rw [hτeq, ← Finset.sum_sub_distrib]
    simp only [decomp, Finset.sum_add_distrib, add_assoc]
  have hmain :
      ‖((1 - ρ) * τ) • D + ∑ i ∈ s, ((1 - ρ) * w i) • x i‖ ≤
        (1 - ρ) * (τ * ‖D‖ + ∑ i ∈ s, w i * ‖x i‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ' hτ),
      mul_add, mul_assoc, Finset.mul_sum]
    apply add_le_add_left
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ' (hw i hi)), mul_assoc]
  have herror :
      ‖∑ i ∈ s, (ρ * w i) • (x i - y i)‖ ≤ ∑ i ∈ s, (ρ * w i) * e i := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ (hw i hi))]
    exact mul_le_mul_of_nonneg_left (he i hi) (mul_nonneg hρ (hw i hi))
  rw [hdiff]
  exact (norm_add_le _ _).trans (add_le_add hmain herror)

theorem scale_weight_le_binWidth {d h w : ℝ}
    (hd : 0 < d) (hh : 0 ≤ h) (hw : w ≤ d + h) :
    (d / (d + h)) * w ≤ d := by
  have hp : 0 < d + h := by linarith
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hp).2
  exact mul_le_mul_of_nonneg_left hw hd.le

theorem scale_loss_le {d h W K : ℝ}
    (hd : 0 < d) (hh : 0 ≤ h) (hW0 : 0 ≤ W) (hW : W ≤ K * d) :
    (1 - d / (d + h)) * W ≤ K * h := by
  have hp : 0 < d + h := by linarith
  have hk : 0 ≤ K := by
    by_contra! hk
    exact (not_lt_of_ge (hW0.trans hW)) (mul_neg_of_neg_of_pos hk hd)
  have hfrac : 1 - d / (d + h) = h / (d + h) := by
    field_simp [hp.ne'] <;> ring
  rw [hfrac, div_mul_eq_mul_div]
  refine (div_le_iff₀ hp).2 ?_
  have h1 := mul_le_mul_of_nonneg_left hW hh
  have h2 := mul_nonneg (mul_nonneg hk hh) hh
  nlinarith only [h1, h2]

end Bellman.SO2.ArcMesh
