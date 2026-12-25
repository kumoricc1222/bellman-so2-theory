import Bellman.Triangle.Mesh
import Mathlib.Topology.Algebra.Order.LiminfLimsup

open Set Filter Topology MeasureTheory Bellman.SO2 Bellman.Calibration
open scoped BigOperators
noncomputable section
namespace Bellman.General

/-- A common scaling of all forces restores the unit prefix constraint. -/
theorem normalize_force {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v w : V} {e : ℝ} (he : 0 ≤ e) (hv : ‖v‖ ≤ 1) (hd : ‖w-v‖ ≤ e) :
    ‖(1+e)⁻¹ • w‖ ≤ 1 := by
  have hp : 0 < 1+e := by linarith
  have hw : ‖w‖ ≤ 1+e := by
    calc
      ‖w‖ = ‖(w-v)+v‖ := by rw [sub_add_cancel]
      _ ≤ ‖w-v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ 1+e := by linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (inv_mul_le_iff₀ hp).2 (by simpa using hw)

theorem normalize_tendsto {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : ℕ → V} {v : V} {e : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 v))
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => (1+e n)⁻¹ • w n) atTop (𝓝 v) := by
  have h : Tendsto (fun n => (1+e n)⁻¹) atTop (𝓝 (1:ℝ)) := by
    simpa using ((tendsto_const_nhds.add he).inv₀ (by norm_num : (1:ℝ)+0 ≠ 0))
  simpa using h.smul hw


/-- Uniform force error tending to zero survives the common normalization. -/
theorem normalized_error_tendsto {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : ℕ → V} {v : V} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hd : ∀ n, ‖w n-v‖ ≤ e n) :
    Tendsto (fun n => (1+e n)⁻¹ • w n) atTop (𝓝 v) := by
  have hw : Tendsto w atTop (𝓝 v) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun n => norm_nonneg _) hd he)
  exact normalize_tendsto hw he

/-- The measure and each vector integral use the same factor. -/
theorem scaled_mass_integral {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure Ω)
    (f : Ω → V) {c : ℝ} (hc : 0 ≤ c) :
    ((ENNReal.ofReal c) • μ).real univ = c * μ.real univ ∧
      (∫ x, f x ∂((ENNReal.ofReal c) • μ)) = c • (∫ x, f x ∂μ) := by
  constructor
  · simp [Measure.real, Measure.smul_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  · rw [integral_smul_measure, ENNReal.toReal_ofReal hc]


theorem normalized_force_error {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v w : V} {e : ℝ} (he : 0 ≤ e) (hv : ‖v‖ ≤ 1) (hd : ‖w-v‖ ≤ e) :
    ‖(1+e)⁻¹ • w - v‖ ≤ 2*e := by
  have hp : 0 < 1+e := by linarith
  have hc : 0 ≤ (1+e)⁻¹ := inv_nonneg.mpr hp.le
  have hc' : (1+e)⁻¹ ≤ 1 := (inv_le_one₀ hp).2 (by linarith)
  have hh : (1+e)⁻¹ • w - v =
      (1+e)⁻¹ • (w-v) + ((1+e)⁻¹-1) • v := by module
  rw [hh]
  calc
    _ ≤ ‖(1+e)⁻¹ • (w-v)‖ + ‖((1+e)⁻¹-1) • v‖ := norm_add_le _ _
    _ = (1+e)⁻¹ * ‖w-v‖ + (1-(1+e)⁻¹) * ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hc, abs_of_nonpos (sub_nonpos.mpr hc')]
      ring
    _ ≤ (1+e)⁻¹ * e + (1-(1+e)⁻¹) * 1 := add_le_add
      (mul_le_mul_of_nonneg_left hd hc) (mul_le_mul_of_nonneg_left hv (by linarith))
    _ ≤ 2*e := by
      have h : (1+e)⁻¹ * (1+e) = 1 := inv_mul_cancel₀ hp.ne'
      nlinarith

/-- Uniformity over any family of prefixes, including a changing finite list. -/
theorem normalized_uniform_tendsto {ι : Type*} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v w : ℕ → ι → V) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (ht : Tendsto e atTop (𝓝 0))
    (hv : ∀ n i, ‖v n i‖ ≤ 1) (hd : ∀ n i, ‖w n i-v n i‖ ≤ e n) :
    Tendsto (fun n => ⨆ i, ‖(1+e n)⁻¹ • w n i - v n i‖) atTop (𝓝 0) := by
  by_cases h : Nonempty ι
  · letI := h
    apply squeeze_zero
    · intro n
      exact (norm_nonneg _).trans (le_ciSup
        (show BddAbove (range (fun i => ‖(1+e n)⁻¹ • w n i - v n i‖)) from
          ⟨2*e n, by rintro _ ⟨i,rfl⟩; exact normalized_force_error (he n) (hv n i) (hd n i)⟩)
        (Classical.choice h))
    · intro n
      exact ciSup_le fun i => normalized_force_error (he n) (hv n i) (hd n i)
    · simpa using (tendsto_const_nhds.mul ht : Tendsto (fun n => (2:ℝ)*e n) _ _)
  · haveI : IsEmpty ι := not_nonempty_iff.mp h
    simp

namespace Forest
variable (T : Forest)

/-- The same multiplier is applied to every prefix and to the measure mass.
The estimate uses the joint three-source mesh, so the error is common. -/
theorem normalized_mesh_prefix {ι : Type*} [Fintype ι] {μ : Measure ℂ} [IsFiniteMeasure μ]
    (a : ℂ → Fin 3 → ι → ℝ) (r : ℂ → ℂ)
    (hn : ∀ q j i, 0 ≤ a q j i) (hs : ∀ q j, ∑ i, a q j i = 1)
    (hi : ∀ i, Integrable (fun q => assigned (T.source q) (a q) i) μ)
    (hr : ∀ i, Integrable (fun q => assigned (T.source (r q)) (a q) i) μ)
    {δ : ℝ} (hd : 0 ≤ δ) (hq : ∀ᵐ q ∂μ, ‖q-r q‖ ≤ δ)
    (s : Finset ι)
    (hp : ‖∑ i ∈ s, ∫ q, assigned (T.source q) (a q) i ∂μ‖ ≤ 1) :
    ‖(1+T.perimeter*μ.real univ*δ)⁻¹ •
      (∑ i ∈ s, ∫ q, assigned (T.source (r q)) (a q) i ∂μ)‖ ≤ 1 := by
  have hper : 0 ≤ T.perimeter := by
    unfold perimeter
    positivity
  apply normalize_force (mul_nonneg (mul_nonneg hper (by positivity)) hd) hp
  rw [norm_sub_rev]
  exact T.mesh_prefix a r hn hs hi hr hq s

end Forest
end Bellman.General



