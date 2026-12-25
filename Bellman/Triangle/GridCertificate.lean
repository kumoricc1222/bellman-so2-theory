import Bellman.Triangle.RescaleGrid

open Set MeasureTheory Bellman.SO2 Bellman.Calibration
open scoped BigOperators
noncomputable section
namespace Bellman.General

/-- Average each source's allocation over one measurable grid cell. -/
def cellAverage {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {κ : Type*} [MeasurableSpace κ] (b : Ω → κ) (k : κ)
    (f : Ω → ℝ) : ℝ :=
  (μ.real (b ⁻¹' {k}))⁻¹ * ∫ x in b ⁻¹' {k}, f x ∂μ

variable {Ω κ : Type*} [MeasurableSpace Ω] [MeasurableSpace κ]
variable [MeasurableSingletonClass κ] (μ : Measure Ω) (b : Ω → κ)

theorem cellAverage_nonneg {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) (k : κ) :
    0 ≤ cellAverage μ b k f := by
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (integral_nonneg hf)

theorem cellAverage_sum {ι : Type*} [Fintype ι] [IsFiniteMeasure μ]
    (f : ι → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (hs : ∀ x, ∑ i, f i x = 1) {k : κ}
    (hk : μ.real (b ⁻¹' {k}) ≠ 0) :
    (∑ i, cellAverage μ b k (f i)) = 1 := by
  classical
  simp only [cellAverage, ← Finset.mul_sum]
  rw [← integral_finset_sum _ (fun i _ => (hf i).integrableOn)]
  simp_rw [hs]
  simp only [integral_const, Measure.real, smul_eq_mul, mul_one]
  simpa [Measure.real] using inv_mul_cancel₀ hk

theorem cellAverage_integral {f : Ω → ℝ} {k : κ}
    (hk : μ.real (b ⁻¹' {k}) ≠ 0) :
    μ.real (b ⁻¹' {k}) * cellAverage μ b k f =
      ∫ x in b ⁻¹' {k}, f x ∂μ := by
  unfold cellAverage
  rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]


theorem cellAverage_assigned {ι : Type*} (a : Ω → Fin 3 → ι → ℝ)
    (ha : ∀ j i, Integrable (fun q => a q j i) μ)
    (g : Fin 3 → ℂ) {k : κ} (hk : μ.real (b ⁻¹' {k}) ≠ 0) (i : ι) :
    μ.real (b ⁻¹' {k}) • assigned g
      (fun j i => cellAverage μ b k (fun q => a q j i)) i =
      ∫ q in b ⁻¹' {k}, assigned g (a q) i ∂μ := by
  classical
  unfold assigned
  rw [Finset.smul_sum]
  rw [integral_finset_sum _ (fun j _ => ((ha j i).integrableOn).smul_const _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul, cellAverage_integral μ b hk]
  exact (integral_smul_const _ _).symm

theorem cellAverage_contact {f : Ω → ℝ} {k : κ} {p : Prop}
    (h : ∀ q, b q = k → f q ≠ 0 → p) (hn : cellAverage μ b k f ≠ 0) : p := by
  by_contra hp
  have hz (q : Ω) (hq : q ∈ b ⁻¹' {k}) : f q = 0 := by
    by_contra hq'
    exact hp (h q (mem_singleton_iff.mp hq) hq')
  apply hn
  unfold cellAverage
  have hi : (∫ q in b ⁻¹' {k}, f q ∂μ) = 0 := by
    apply setIntegral_eq_zero_of_ae_eq_zero
    filter_upwards [] with q hq
    exact hz q hq
  rw [hi, mul_zero]


theorem cell_integral_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [Fintype κ] (hb : Measurable b) (f : Ω → V)
    (hf : Integrable f μ) :
    (∑ k, ∫ q in b ⁻¹' {k}, f q ∂μ) = ∫ q, f q ∂μ := by
  classical
  have he : (⋃ k, b ⁻¹' {k}) = univ := by ext q; simp
  have hd : Pairwise (Function.onFun Disjoint (fun k => b ⁻¹' {k})) := by
    intro k l h
    change Disjoint (b ⁻¹' {k}) (b ⁻¹' {l})
    rw [disjoint_left]
    intro q hq hq'
    exact h ((mem_singleton_iff.mp hq).symm.trans (mem_singleton_iff.mp hq'))
  rw [← integral_fintype_iUnion (fun k => hb (measurableSet_singleton k)) hd
    (fun _ => hf.integrableOn), he, Measure.restrict_univ]

/-- Exact quadrature for the force after replacing directions by cell
representatives. This equality uses the same cell masses for every vertex. -/
theorem cellAverage_quadrature {ι : Type*} [Fintype κ] [Fintype ι]
    (hb : Measurable b) [IsFiniteMeasure μ]
    (g : κ → Fin 3 → ℂ) (a : Ω → Fin 3 → ι → ℝ)
    (ha : ∀ j i, Integrable (fun q => a q j i) μ)
    (hk : ∀ k, μ.real (b ⁻¹' {k}) ≠ 0)
    (hf : ∀ i, Integrable (fun q => assigned (g (b q)) (a q) i) μ) (i : ι) :
    (∑ k, μ.real (b ⁻¹' {k}) • assigned (g k)
      (fun j i => cellAverage μ b k (fun q => a q j i)) i) =
      ∫ q, assigned (g (b q)) (a q) i ∂μ := by
  classical
  rw [← cell_integral_sum μ b hb _ (hf i)]
  apply Finset.sum_congr rfl
  intro k _
  rw [cellAverage_assigned μ b a ha (g k) (hk k) i]
  symm
  apply setIntegral_congr_fun (hb (measurableSet_singleton k))
  intro q hq
  change assigned (g (b q)) (a q) i = assigned (g k) (a q) i
  rw [mem_singleton_iff.mp hq]


/-- Extend averaged coefficients from the finite set of representatives.
Outside that set the original measurable allocation is retained. -/
def gridLift {κ ι : Type*} [Fintype κ] (z : κ → ℂ)
    (A : κ → Fin 3 → ι → ℝ) (a : ℂ → Fin 3 → ι → ℝ)
    (q : ℂ) (j : Fin 3) (i : ι) : ℝ :=
  if q ∈ range z then ∑ k, if q = z k then A k j i else 0 else a q j i

theorem gridLift_at {κ ι : Type*} [Fintype κ] (z : κ → ℂ) (hz : Function.Injective z)
    (A : κ → Fin 3 → ι → ℝ) (a : ℂ → Fin 3 → ι → ℝ) (k : κ) :
    gridLift z A a (z k) = A k := by
  classical
  funext j i
  simp [gridLift, hz.eq_iff]

theorem gridLift_measurable {κ ι : Type*} [Fintype κ] (z : κ → ℂ)
    (A : κ → Fin 3 → ι → ℝ) (a : ℂ → Fin 3 → ι → ℝ)
    (ha : ∀ j i, Measurable (fun q => a q j i)) (j : Fin 3) (i : ι) :
    Measurable (fun q => gridLift z A a q j i) := by
  classical
  unfold gridLift
  apply Measurable.ite (Set.finite_range z).measurableSet _ (ha j i)
  apply Finset.measurable_sum
  intro k _
  exact Measurable.ite (measurableSet_singleton (z k)) measurable_const measurable_const


theorem measurable_assigned {ι : Type*} (T : Forest)
    (a : ℂ → Fin 3 → ι → ℝ) (ha : ∀ j i, Measurable (fun q => a q j i))
    (i : ι) : Measurable (fun q => assigned (T.source q) (a q) i) := by
  unfold assigned
  apply Finset.measurable_sum
  intro j _
  have h : Measurable (fun q : ℂ => T.source q j) := by
    fin_cases j <;> simp [Forest.source] <;> fun_prop
  exact (ha j i).smul h


theorem gridLift_integral {κ ι : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [Fintype ι] (T : Forest)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (b : ℂ → κ) (z : κ → ℂ)
    (hb : Measurable b) (hz : Measurable z) (hzinj : Function.Injective z)
    (a : ℂ → Fin 3 → ι → ℝ) (ha : ∀ j i, Measurable (fun q => a q j i))
    (hai : ∀ j i, Integrable (fun q => a q j i) μ)
    (hk : ∀ k, μ.real (b ⁻¹' {k}) ≠ 0)
    (hf : ∀ i, Integrable (fun q => assigned (T.source (z (b q))) (a q) i) μ)
    (i : ι) :
    let A := fun k j i => cellAverage μ b k (fun q => a q j i)
    (∫ q, assigned (T.source q) (gridLift z A a q) i ∂((μ.map b).map z)) =
      ∫ q, assigned (T.source (z (b q))) (a q) i ∂μ := by
  classical
  dsimp only
  rw [integral_map hz.aemeasurable
    (measurable_assigned T _ (gridLift_measurable z _ a ha) i).aestronglyMeasurable]
  rw [integral_fintype _ Integrable.of_finite]
  simp only [gridLift_at z hzinj]
  simp only [Measure.real, Measure.map_apply hb (measurableSet_singleton _)]
  exact cellAverage_quadrature μ b hb (fun k => T.source (z k)) a hai hk hf i


namespace Forest
variable (T : Forest)

/-- A finite grid with positive cell masses yields a genuine certificate after
averaging allocations in each cell and scaling the pushed-forward measure. -/
theorem grid_certificate {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {n : ℕ} (x : ℕ → ℂ) (xs : List ℂ)
    (hx : xs = (List.range (n+1)).map x) (M : ℝ)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (b : ℂ → κ) (z : κ → ℂ)
    (hb : Measurable b) (hz : Measurable z) (hzi : Function.Injective z)
    (hunit : ∀ k, ‖z k‖ = 1) (hk : ∀ k, μ.real (b ⁻¹' {k}) ≠ 0)
    (a : ℂ → Fin 3 → Fin (n+1) → ℝ)
    (ha : ∀ j i, Measurable (fun q => a q j i))
    (hai : ∀ j i, Integrable (fun q => a q j i) μ)
    (hn : ∀ q j i, 0 ≤ a q j i) (hs : ∀ q j, ∑ i, a q j i = 1)
    (hcontact : ∀ q j i, a q j i ≠ 0 → dot (T.source q j) (x i.val) =
      support (nodes xs) (T.source q j))
    (hpres : ∀ q j i, a q j i ≠ 0 → dot (T.source (z (b q)) j) (x i.val) =
      support (nodes xs) (T.source (z (b q)) j))
    (hf : ∀ i, Integrable (fun q => assigned (T.source (z (b q))) (a q) i) μ)
    {c : ℝ} (hc : 0 ≤ c) (hm : M ≤ c * μ.real univ)
    (hp : ∀ k < n, ‖c • (∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter
      (fun i => i.val ≤ k), ∫ q, assigned (T.source (z (b q))) (a q) i ∂μ)‖ ≤ 1) :
    T.Certified M xs := by
  classical
  let A := fun k j i => cellAverage μ b k (fun q => a q j i)
  let ν := (ENNReal.ofReal c) • ((μ.map b).map z)
  have hfin : IsFiniteMeasure ν := by
    constructor
    simp [ν, Measure.smul_apply, ENNReal.mul_lt_top]
  letI := hfin
  have hmass : ν.real univ = c * μ.real univ := by
    dsimp [ν]
    rw [(scaled_mass_integral _ (fun _ : ℂ => (0:ℂ)) hc).1]
    simp [Measure.real, Measure.map_apply hz MeasurableSet.univ,
      Measure.map_apply hb MeasurableSet.univ]
  refine ⟨n,x,hx,ν,hfin,hm.trans_eq hmass.symm,?_,gridLift z A a,
    gridLift_measurable z A a ha,?_,?_,?_,?_⟩
  · dsimp [ν]
    apply Measure.ae_smul_measure
    apply (ae_map_iff hz.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)).2
    exact Filter.Eventually.of_forall hunit
  · intro q j i
    by_cases h : q ∈ range z
    · obtain ⟨k,rfl⟩ := h
      rw [gridLift_at z hzi]
      exact cellAverage_nonneg μ b (fun q => hn q j i) _
    · simpa [gridLift,h] using hn q j i
  · intro q j
    by_cases h : q ∈ range z
    · obtain ⟨k,rfl⟩ := h
      rw [gridLift_at z hzi]
      exact cellAverage_sum μ b (fun i q => a q j i) (hai j) (fun q => hs q j) (hk k)
    · simpa [gridLift,h] using hs q j
  · intro q j i hq
    by_cases h : q ∈ range z
    · obtain ⟨k,rfl⟩ := h
      rw [gridLift_at z hzi] at hq
      apply cellAverage_contact μ b (p := _) _ hq
      intro v hv hv'
      simpa [hv] using hpres v j i hv'
    · exact hcontact q j i (by simpa [gridLift,h] using hq)
  · intro k hkn
    have eq (i : Fin (n+1)) :
        (∫ q, assigned (T.source q) (gridLift z A a q) i ∂ν) =
          c • (∫ q, assigned (T.source (z (b q))) (a q) i ∂μ) := by
      dsimp [ν]
      rw [integral_smul_measure, ENNReal.toReal_ofReal hc]
      rw [gridLift_integral T μ b z hb hz hzi a ha hai hk hf i]
      rfl
    simp_rw [eq]
    rw [← Finset.smul_sum]
    exact hp k hkn


/-- Apply the joint mesh error to the finite pushforward certificate. -/
theorem mesh_grid_certificate {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {n : ℕ} (x : ℕ → ℂ) (xs : List ℂ)
    (hx : xs = (List.range (n+1)).map x) (M : ℝ)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (b : ℂ → κ) (z : κ → ℂ)
    (hb : Measurable b) (hz : Measurable z) (hzi : Function.Injective z)
    (hunit : ∀ k, ‖z k‖ = 1) (hk : ∀ k, μ.real (b ⁻¹' {k}) ≠ 0)
    (a : ℂ → Fin 3 → Fin (n+1) → ℝ)
    (ha : ∀ j i, Measurable (fun q => a q j i))
    (hai : ∀ j i, Integrable (fun q => a q j i) μ)
    (hn : ∀ q j i, 0 ≤ a q j i) (hs : ∀ q j, ∑ i, a q j i = 1)
    (hcontact : ∀ q j i, a q j i ≠ 0 → dot (T.source q j) (x i.val) =
      support (nodes xs) (T.source q j))
    (hpres : ∀ q j i, a q j i ≠ 0 → dot (T.source (z (b q)) j) (x i.val) =
      support (nodes xs) (T.source (z (b q)) j))
    (hi : ∀ i, Integrable (fun q => assigned (T.source q) (a q) i) μ)
    (hr : ∀ i, Integrable (fun q => assigned (T.source (z (b q))) (a q) i) μ)
    {δ : ℝ} (hd : 0 ≤ δ) (hq : ∀ᵐ q ∂μ, ‖q-z (b q)‖ ≤ δ)
    (hm : M ≤ (1+T.perimeter*μ.real univ*δ)⁻¹ * μ.real univ)
    (hp : ∀ k < n, ‖∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter
      (fun i => i.val ≤ k), ∫ q, assigned (T.source q) (a q) i ∂μ‖ ≤ 1) :
    T.Certified M xs := by
  classical
  have hper : 0 ≤ T.perimeter := by unfold perimeter; positivity
  have he : 0 ≤ T.perimeter*μ.real univ*δ := mul_nonneg (mul_nonneg hper (by positivity)) hd
  apply T.grid_certificate x xs hx M μ b z hb hz hzi hunit hk a ha hai hn hs
    hcontact hpres hr (inv_nonneg.mpr (by linarith : 0 ≤ 1+T.perimeter*μ.real univ*δ)) hm
  intro k hkn
  exact T.normalized_mesh_prefix a (fun q => z (b q)) hn hs hi hr hd hq
    ((Finset.univ : Finset (Fin (n+1))).filter (fun i => i.val ≤ k)) (hp k hkn)

end Forest

end Bellman.General











