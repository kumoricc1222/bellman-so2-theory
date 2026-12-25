import Bellman.Triangle.JointLaw

open Set MeasureTheory Bellman.SO2 Bellman.Calibration
noncomputable section
namespace Bellman.General.Forest

/-- For an escaping arc-length path with a unit tail bound, sharpness
of the length inequality is equivalent to both contact equalities.
The source marginal is specified as a measure, not by work identities. -/
theorem joint_equality (T : Forest) {Ω : Type*} [MeasurableSpace Ω]
    (π : Measure Ω) [IsFiniteMeasure π] (μ : Measure ℂ) [IsFiniteMeasure μ]
    (hu : ∀ᵐ r ∂μ, ‖r‖ = 1)
    (P : ℝ → ℂ) (hl : LipschitzWith 1 P) {L : ℝ} (hL : 0 ≤ L)
    (len : eVariationOn P (Icc 0 L) = ENNReal.ofReal L)
    (esc : T.escapes (P '' Icc 0 L))
    (τ : Ω → ℝ) (hτ : Measurable τ) (ht : ∀ ω, τ ω ∈ Icc 0 L)
    (q : Ω → ℂ) (j : Ω → Fin 3) (unit : ∀ ω, ‖q ω‖ = 1)
    (hm : Measurable (fun w => (q w,j w)))
    (law : π.map (fun w => (q w,j w)) = μ.prod Measure.count)
    (contact : ∀ᵐ ω ∂π, dot (T.source (q ω) (j ω)) (P (τ ω)) =
      support (P '' Icc 0 L) (T.source (q ω) (j ω)))
    (bound : ∀ᵐ s ∂(volume.restrict (Ioc 0 L)),
      ‖∫ ω, (if s < τ ω then T.source (q ω) (j ω) else 0) ∂π‖ ≤ 1) :
    L = T.R * μ.real univ ↔
      (∀ᵐ r ∂μ, T.phi (P '' Icc 0 L) r = T.R) ∧
      (∀ᵐ s ∂(volume.restrict (Ioc 0 L)),
        (∫ ω, (if s < τ ω then T.source (q ω) (j ω) else 0) ∂π) = deriv P s) := by
  let S := P '' Icc 0 L
  let ν := (volume : Measure ℝ).restrict (Ioc 0 L)
  let v := fun ω => T.source (q ω) (j ω)
  let Q := fun s => ∫ ω, (if s < τ ω then v ω else 0) ∂π
  haveI : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have k : IsCompact S := isCompact_Icc.image hl.continuous
  have e : S.Nonempty := (nonempty_Icc.mpr hL).image P
  have c : ∀ i, Continuous (fun r => T.source r i) := by
    intro i
    fin_cases i <;> simp [source] <;> fun_prop
  have hv : Measurable v :=
    (show Continuous (Function.uncurry T.source) from
      continuous_prod_of_discrete_right.mpr c).measurable.comp hm
  have bal : (∫ ω, v ω ∂π) = 0 := by
    unfold v
    rw [source_law π μ hu q j hm law T.source c]
    simp [T.sum_source]
  have bd : ∀ ω, ‖v ω‖ ≤ ‖T.u‖ + ‖T.v‖ + ‖T.w‖ := by
    intro ω
    unfold v
    generalize j ω = i
    fin_cases i <;> simp [source,norm_mul,unit] <;>
      linarith [norm_nonneg T.u,norm_nonneg T.v,norm_nonneg T.w]
  have vel (s : ℝ) : ‖deriv P s‖ ≤ 1 := by simpa using norm_deriv_le_of_lipschitz hl (x₀ := s)
  obtain ⟨a,_,b⟩ := tail_integrability (μ := π) (ν := ν) τ (deriv P) v hτ
    (measurable_deriv P) hv 1 _ vel bd
  have iq : Integrable (fun s => dot (deriv P s) (Q s)) ν := by
    apply b.integral_prod_left.congr
    filter_upwards [] with s
    unfold Q
    rw [dot_integral_right _ _ (a s)]
    apply integral_congr_ae
    filter_upwards [] with ω
    simp only [Function.uncurry]
    split_ifs <;> simp
  have hw : (∫ r, T.phi S r ∂μ) = ∫ s, dot (deriv P s) (Q s) ∂ν := by
    unfold Q ν
    rw [arc_work P hl τ v hτ ht hv _ bd bal,integral_congr_ae contact]
    rw [source_law π μ hu q j hm law (fun r i => support S (T.source r i))
      (fun i => (support_cont k e).comp (c i))]
    simp_rw [T.sum_support]
  have ip : Integrable (T.phi S) μ := by
    have d := support_cont k e
    have hc : Continuous (T.phi S) :=
      ((d.comp (continuous_id.mul continuous_const)).add
        (d.comp (continuous_id.mul continuous_const))).add (d.comp (continuous_id.mul continuous_const))
    obtain ⟨C,hC⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn hc.continuousOn
    apply Integrable.mono' (integrable_const C) hc.aestronglyMeasurable
    filter_upwards [hu] with r hr
    exact hC r (by simpa using hr)
  have feasible := (T.le_m k e T.R).mp ((T.criterion k e).mp esc)
  have hR : ∀ᵐ r ∂μ, T.R ≤ T.phi S r := hu.mono feasible
  have eq := calibration_equality_iff (deriv P) Q (T.phi S) T.R ip iq hR
    (arc_speed P hl hL len) bound hw
  have vol : ν.real univ = L := by simp [ν,Measure.real,Real.volume_Ioc,hL]
  rw [vol] at eq
  exact eq

end Bellman.General.Forest
