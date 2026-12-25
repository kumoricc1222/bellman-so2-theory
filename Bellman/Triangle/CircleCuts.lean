import Bellman.Triangle.WindowTail
import Bellman.Triangle.ProtectedFinite

open Set MeasureTheory Bellman.SO2
noncomputable section
namespace Bellman.General

/-- A change of side on the unit circle must pass an endpoint, including
the case where the point on the endpoint was assigned to either side. -/
theorem circle_crossing {q r : ℂ} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (near : ‖q-r‖ < 1) (f : ℂ → ℝ) (hf : Continuous f)
    (opp : f q ≤ 0 ∧ 0 ≤ f r ∨ f r ≤ 0 ∧ 0 ≤ f q) :
    ∃ z, ‖z‖ = 1 ∧ f z = 0 ∧ dist q z ≤ 2 * ‖q-r‖ := by
  let p (t : ℝ) := q - t • (q-r)
  have small (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖q - p t‖ ≤ ‖q-r‖ := by
    simp only [p,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have nz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖p t‖ ≠ 0 := by
    intro e
    have h := (small t ht).trans_lt near
    simpa [norm_eq_zero.mp e,hq] using h
  let b (t : ℝ) := ‖p t‖⁻¹ • p t
  have pc : Continuous p := by unfold p; fun_prop
  have bc : ContinuousOn b (Icc (0:ℝ) 1) :=
    (pc.norm.continuousOn.inv₀ nz).smul pc.continuousOn
  have h0 : b 0 = q := by simp [b,p,hq]
  have h1 : b 1 = r := by simp [b,p,hr]
  have crosses : (0:ℝ) ∈ (f ∘ b) '' Icc (0:ℝ) 1 := by
    have hc := hf.comp_continuousOn bc
    rcases opp with h|h
    · apply intermediate_value_Icc zero_le_one hc
      simpa only [Function.comp_apply,h0,h1,mem_Icc] using h
    · apply intermediate_value_Icc' zero_le_one hc
      simpa only [Function.comp_apply,h0,h1,mem_Icc] using h
  obtain ⟨t,ht,he⟩ := crosses
  have hn : ‖b t‖ = 1 := by
    unfold b
    rw [norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖p t‖⁻¹),inv_mul_cancel₀ (nz t ht)]
  refine ⟨b t,hn,he,?_⟩
  have h : ‖p t - b t‖ ≤ ‖q - p t‖ := by
    have eq : p t = ‖p t‖ • b t := by simp only [b,smul_smul,mul_inv_cancel₀ (nz t ht),one_smul]
    calc
      _ = ‖(‖p t‖ - 1) • b t‖ := by rw [sub_smul,one_smul,← eq]
      _ = |‖p t‖ - ‖q‖| := by rw [norm_smul,hn,hq,mul_one,Real.norm_eq_abs]
      _ ≤ _ := by
        rw [norm_sub_rev q (p t)]
        simpa only [Real.dist_eq,dist_eq_norm] using dist_norm_norm_le (p t) q
  apply (dist_triangle q (p t) (b t)).trans
  rw [dist_eq_norm,dist_eq_norm]
  linarith [small t ht]

/-- All arcs with boundary in two endpoints are controlled at once.
Membership at either endpoint can be fixed arbitrarily. The measurable
grid map need only move unit inputs a small distance and fix protected atoms. -/
theorem uniform_circle_cuts {μ : Measure ℂ} [IsFiniteMeasure μ]
    {v : ℂ → ℂ} (hv : Integrable v μ) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ᵐ q ∂μ, ‖v q‖ ≤ R) {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset ℂ, (↑F : Set ℂ) ⊆ atoms μ ∧ ∃ δ > 0,
      ∀ g : ℂ → ℂ, Measurable g → EqOn g id (↑F : Set ℂ) →
        (∀ q, ‖q‖ = 1 → ‖g q‖ = 1 ∧ ‖q-g q‖ < δ) →
      ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ∀ f : ℂ → ℝ, Continuous f →
        (∀ z, ‖z‖ = 1 → f z = 0 → z = x ∨ z = y) →
      ∀ A : Set ℂ, MeasurableSet A →
        (∀ z, ‖z‖ = 1 → (0 < f z → z ∈ A) ∧ (z ∈ A → 0 ≤ f z)) →
      ‖(∫ z in {z | ‖z‖ = 1} ∩ A, v z ∂μ) -
        ∫ z in {z | ‖z‖ = 1} ∩ (g ⁻¹' A), v z ∂μ‖ ≤ 2*R*ε := by
  obtain ⟨F,hF,d,hd,err⟩ := two_window_cut_error hv hR hb (isCompact_sphere (0:ℂ) 1) he
  refine ⟨F,hF,min 1 (d/2),by positivity,?_⟩
  intro g hg fix close x y hx hy f hf ends A hA side
  have unit : MeasurableSet {z : ℂ | ‖z‖ = 1} := measurableSet_eq_fun measurable_norm measurable_const
  apply err x (by simpa using hx) y (by simpa using hy) _ _ (unit.inter hA) (unit.inter (hg hA))
  intro z hz
  by_cases h : ‖z‖ = 1
  · simp only [mem_inter_iff,mem_setOf_eq,h,true_and,mem_preimage]
    by_cases p : z ∈ (↑F : Set ℂ)
    · rw [fix p]; rfl
    obtain ⟨hu,hd'⟩ := close z h
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hd'
    by_contra bad
    have opp : f z ≤ 0 ∧ 0 ≤ f (g z) ∨ f (g z) ≤ 0 ∧ 0 ≤ f z := by
      by_cases a : z ∈ A
      · have b : g z ∉ A := fun b => bad (iff_of_true a b)
        exact .inr ⟨le_of_not_gt (mt (side _ hu).1 b),(side _ h).2 a⟩
      · have b : g z ∈ A := by by_contra b; exact bad (iff_of_false a b)
        exact .inl ⟨le_of_not_gt (mt (side _ h).1 a),(side _ hu).2 b⟩
    obtain ⟨w,hw,ew,dist⟩ := circle_crossing h hu h1 f hf opp
    have hdw : z ∈ Metric.ball w d := Metric.mem_ball.mpr (by linarith)
    rcases ends w hw ew with rfl|rfl
    · exact hz (.inl ⟨hdw,p⟩)
    · exact hz (.inr ⟨hdw,p⟩)
  · simp [h]

end Bellman.General
