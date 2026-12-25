import Bellman.Triangle.GridCertificate

open Set MeasureTheory Bellman.SO2 Bellman.Calibration
open scoped BigOperators
noncomputable section
namespace Bellman.General

theorem cellAverage_contact_ae {Ω κ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace κ] (μ : Measure Ω) (b : Ω → κ)
    {f : Ω → ℝ} {k : κ} {p : Prop} (hb : Measurable b)
    [MeasurableSingletonClass κ]
    (h : ∀ᵐ q ∂μ, b q = k → f q ≠ 0 → p)
    (hn : cellAverage μ b k f ≠ 0) : p := by
  classical
  by_contra hp
  have hz : ∀ᵐ q ∂μ, q ∈ b ⁻¹' {k} → f q = 0 := by
    filter_upwards [h] with q hq hmem
    by_contra he
    exact hp (hq (mem_singleton_iff.mp hmem) he)
  apply hn
  unfold cellAverage
  have hi : (∫ q in b ⁻¹' {k}, f q ∂μ) = 0 := by
    exact setIntegral_eq_zero_of_ae_eq_zero hz
  rw [hi, mul_zero]


/-- A certificate whose direction measure is concentrated on a finite set. -/
def Forest.FinitelyCertified (T : Forest) (M : ℝ) (xs : List ℂ) : Prop :=
  ∃ (n : ℕ) (x : ℕ → ℂ), xs = (List.range (n+1)).map x ∧
  ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ (∃ s : Finset ℂ, μ (↑s : Set ℂ)ᶜ = 0) ∧
    M ≤ μ.real univ ∧ (∀ᵐ q ∂μ, ‖q‖ = 1) ∧
  ∃ a : ℂ → Fin 3 → Fin (n+1) → ℝ,
    (∀ j i, Measurable (fun q => a q j i)) ∧
    (∀ q j i, 0 ≤ a q j i) ∧
    (∀ q j, ∑ i, a q j i = 1) ∧
    (∀ q j i, a q j i ≠ 0 → dot (T.source q j) (x i.val) =
      support (nodes xs) (T.source q j)) ∧
    ∀ k < n, ‖∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter
      (fun i => i.val ≤ k), ∫ q, assigned (T.source q) (a q) i ∂μ‖ ≤ 1

theorem Forest.FinitelyCertified.toCertified {T : Forest} {M : ℝ} {xs : List ℂ}
    (h : T.FinitelyCertified M xs) : T.Certified M xs := by
  obtain ⟨n,x,hx,μ,hf,_,hm,hu,a,ha,hn,hs,hp,hk⟩ := h
  exact ⟨n,x,hx,μ,hf,hm,hu,a,ha,hn,hs,hp,hk⟩

namespace Forest
variable (T : Forest)

/-- A finite grid with positive cell masses yields a genuine certificate after
averaging allocations in each cell and scaling the pushed-forward measure. -/
theorem grid_certificate_ae {κ : Type*} [Fintype κ] [MeasurableSpace κ]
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
    (hpres : ∀ᵐ q ∂μ, ∀ j i, a q j i ≠ 0 → dot (T.source (z (b q)) j) (x i.val) =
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
      apply cellAverage_contact_ae μ b hb (p := _) _ hq
      filter_upwards [hpres] with v hv he he'
      simpa [he] using hv j i he'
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




/-- A finite grid with positive cell masses yields a genuine certificate after
averaging allocations in each cell and scaling the pushed-forward measure. -/
theorem grid_finitelyCertified_ae {κ : Type*} [Fintype κ] [MeasurableSpace κ]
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
    (hpres : ∀ᵐ q ∂μ, ∀ j i, a q j i ≠ 0 → dot (T.source (z (b q)) j) (x i.val) =
      support (nodes xs) (T.source (z (b q)) j))
    (hf : ∀ i, Integrable (fun q => assigned (T.source (z (b q))) (a q) i) μ)
    {c : ℝ} (hc : 0 ≤ c) (hm : M ≤ c * μ.real univ)
    (hp : ∀ k < n, ‖c • (∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter
      (fun i => i.val ≤ k), ∫ q, assigned (T.source (z (b q))) (a q) i ∂μ)‖ ≤ 1) :
    T.FinitelyCertified M xs := by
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
  have hsup : ∃ s : Finset ℂ, ν (↑s : Set ℂ)ᶜ = 0 := by
    refine ⟨(Set.finite_range z).toFinset, ?_⟩
    have he : z ⁻¹' (range z)ᶜ = ∅ := by ext k; simp
    dsimp [ν]
    simp [Measure.smul_apply, Measure.map_apply hz (Set.finite_range z).measurableSet.compl, he]
  refine ⟨n,x,hx,ν,hfin,hsup,hm.trans_eq hmass.symm,?_,gridLift z A a,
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
      apply cellAverage_contact_ae μ b hb (p := _) _ hq
      filter_upwards [hpres] with v hv he he'
      simpa [he] using hv j i he'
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




end Forest

/-- Remove cells of zero mass without changing the representative almost
everywhere. The new index type contains only positive-mass cells. -/
theorem prune_grid {Ω κ : Type*} [MeasurableSpace Ω] [MeasurableSpace κ]
    [Fintype κ] [DiscreteMeasurableSpace κ]
    (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ]
    (b : Ω → κ) (hb : Measurable b) :
    ∃ b' : Ω → {k : κ // μ.real (b ⁻¹' {k}) ≠ 0},
      Measurable b' ∧
      (∀ k, μ.real (b' ⁻¹' {k}) ≠ 0) ∧
      (∀ᵐ q ∂μ, (b' q).val = b q) := by
  classical
  have he : ∀ᵐ q ∂μ, μ.real (b ⁻¹' {b q}) ≠ 0 := by
    have h : ∀ k, ∀ᵐ q ∂μ, b q = k → μ.real (b ⁻¹' {k}) ≠ 0 := by
      intro k
      by_cases hk : μ.real (b ⁻¹' {k}) ≠ 0
      · exact Filter.Eventually.of_forall (fun _ _ => hk)
      have hz : μ (b ⁻¹' {k}) = 0 :=
        (measureReal_eq_zero_iff).mp (not_ne_iff.mp hk)
      have hn : ∀ᵐ q ∂μ, b q ≠ k := by
        rw [ae_iff]
        simpa only [not_not, Set.preimage, Set.mem_singleton_iff] using hz
      filter_upwards [hn] with q hq heq
      exact (hq heq).elim
    have hh : ∀ᵐ q ∂μ, ∀ k, b q = k → μ.real (b ⁻¹' {k}) ≠ 0 :=
      ae_all_iff.mpr h
    filter_upwards [hh] with q hq
    exact hq (b q) rfl
  obtain ⟨q₀,hq₀⟩ := he.exists
  let k₀ : {k : κ // μ.real (b ⁻¹' {k}) ≠ 0} := ⟨b q₀, hq₀⟩
  let g : κ → {k : κ // μ.real (b ⁻¹' {k}) ≠ 0} := fun k =>
    if h : μ.real (b ⁻¹' {k}) ≠ 0 then ⟨k,h⟩ else k₀
  let b' := g ∘ b
  have hg : Measurable g := Measurable.of_discrete
  have hEq : ∀ᵐ q ∂μ, (b' q).val = b q := by
    filter_upwards [he] with q hq
    simp [b', g, hq]
  refine ⟨b', hg.comp hb, ?_, hEq⟩
  intro k
  have hs : (b' ⁻¹' {k}) =ᵐ[μ] (b ⁻¹' {k.val}) := by
    filter_upwards [hEq] with q hq
    change (b' q = k) = (b q = k.val)
    apply propext
    constructor
    · intro h; simpa [h] using hq.symm
    · intro h; exact Subtype.ext (hq.trans h)
  rw [measureReal_congr hs]
  exact k.property


namespace Forest
variable (T : Forest)

/-- Apply the certificate construction after discarding zero-mass cells.
The representative need only preserve the contacts almost everywhere. -/
theorem pruned_grid_certificate {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [DiscreteMeasurableSpace κ] {n : ℕ} (x : ℕ → ℂ) (xs : List ℂ)
    (hx : xs = (List.range (n+1)).map x) (M : ℝ)
    (μ : Measure ℂ) [IsFiniteMeasure μ] [NeZero μ]
    (b : ℂ → κ) (z : κ → ℂ) (hb : Measurable b) (hz : Measurable z)
    (hzi : Function.Injective z) (hunit : ∀ k, ‖z k‖ = 1)
    (a : ℂ → Fin 3 → Fin (n+1) → ℝ)
    (ha : ∀ j i, Measurable (fun q => a q j i))
    (hai : ∀ j i, Integrable (fun q => a q j i) μ)
    (hn : ∀ q j i, 0 ≤ a q j i) (hs : ∀ q j, ∑ i, a q j i = 1)
    (hcontact : ∀ q j i, a q j i ≠ 0 → dot (T.source q j) (x i.val) =
      support (nodes xs) (T.source q j))
    (hpres : ∀ᵐ q ∂μ, ∀ j i, a q j i ≠ 0 → dot (T.source (z (b q)) j) (x i.val) =
      support (nodes xs) (T.source (z (b q)) j))
    (hf : ∀ i, Integrable (fun q => assigned (T.source (z (b q))) (a q) i) μ)
    {c : ℝ} (hc : 0 ≤ c) (hm : M ≤ c * μ.real univ)
    (hp : ∀ k < n, ‖c • (∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter
      (fun i => i.val ≤ k), ∫ q, assigned (T.source (z (b q))) (a q) i ∂μ)‖ ≤ 1) :
    T.Certified M xs := by
  classical
  obtain ⟨b',hb',hk',he⟩ := prune_grid μ b hb
  let z' := fun k : {k : κ // μ.real (b ⁻¹' {k}) ≠ 0} => z k.val
  have hz' : Measurable z' := hz.comp measurable_subtype_coe
  have hzi' : Function.Injective z' := hzi.comp Subtype.val_injective
  have he' : ∀ᵐ q ∂μ, z' (b' q) = z (b q) := he.mono fun q h => congrArg z h
  have hf' (i : Fin (n+1)) :
      Integrable (fun q => assigned (T.source (z' (b' q))) (a q) i) μ := by
    apply (hf i).congr
    filter_upwards [he'] with q h
    rw [h]
  have hi' (i : Fin (n+1)) :
      (∫ q, assigned (T.source (z' (b' q))) (a q) i ∂μ) =
        ∫ q, assigned (T.source (z (b q))) (a q) i ∂μ := by
    apply integral_congr_ae
    filter_upwards [he'] with q h
    rw [h]
  have hpres' : ∀ᵐ q ∂μ, ∀ j i, a q j i ≠ 0 → dot (T.source (z' (b' q)) j) (x i.val) =
      support (nodes xs) (T.source (z' (b' q)) j) := by
    filter_upwards [hpres, he'] with q hq heq
    simpa only [heq] using hq
  apply T.grid_certificate_ae x xs hx M μ b' z' hb' hz' hzi'
    (fun k => hunit k.val) hk' a ha hai hn hs hcontact hpres' hf' hc hm
  intro k hkn
  simp_rw [hi']
  exact hp k hkn


/-- Apply the certificate construction after discarding zero-mass cells.
The representative need only preserve the contacts almost everywhere. -/
theorem pruned_grid_finitelyCertified {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [DiscreteMeasurableSpace κ] {n : ℕ} (x : ℕ → ℂ) (xs : List ℂ)
    (hx : xs = (List.range (n+1)).map x) (M : ℝ)
    (μ : Measure ℂ) [IsFiniteMeasure μ] [NeZero μ]
    (b : ℂ → κ) (z : κ → ℂ) (hb : Measurable b) (hz : Measurable z)
    (hzi : Function.Injective z) (hunit : ∀ k, ‖z k‖ = 1)
    (a : ℂ → Fin 3 → Fin (n+1) → ℝ)
    (ha : ∀ j i, Measurable (fun q => a q j i))
    (hai : ∀ j i, Integrable (fun q => a q j i) μ)
    (hn : ∀ q j i, 0 ≤ a q j i) (hs : ∀ q j, ∑ i, a q j i = 1)
    (hcontact : ∀ q j i, a q j i ≠ 0 → dot (T.source q j) (x i.val) =
      support (nodes xs) (T.source q j))
    (hpres : ∀ᵐ q ∂μ, ∀ j i, a q j i ≠ 0 → dot (T.source (z (b q)) j) (x i.val) =
      support (nodes xs) (T.source (z (b q)) j))
    (hf : ∀ i, Integrable (fun q => assigned (T.source (z (b q))) (a q) i) μ)
    {c : ℝ} (hc : 0 ≤ c) (hm : M ≤ c * μ.real univ)
    (hp : ∀ k < n, ‖c • (∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter
      (fun i => i.val ≤ k), ∫ q, assigned (T.source (z (b q))) (a q) i ∂μ)‖ ≤ 1) :
    T.FinitelyCertified M xs := by
  classical
  obtain ⟨b',hb',hk',he⟩ := prune_grid μ b hb
  let z' := fun k : {k : κ // μ.real (b ⁻¹' {k}) ≠ 0} => z k.val
  have hz' : Measurable z' := hz.comp measurable_subtype_coe
  have hzi' : Function.Injective z' := hzi.comp Subtype.val_injective
  have he' : ∀ᵐ q ∂μ, z' (b' q) = z (b q) := he.mono fun q h => congrArg z h
  have hf' (i : Fin (n+1)) :
      Integrable (fun q => assigned (T.source (z' (b' q))) (a q) i) μ := by
    apply (hf i).congr
    filter_upwards [he'] with q h
    rw [h]
  have hi' (i : Fin (n+1)) :
      (∫ q, assigned (T.source (z' (b' q))) (a q) i ∂μ) =
        ∫ q, assigned (T.source (z (b q))) (a q) i ∂μ := by
    apply integral_congr_ae
    filter_upwards [he'] with q h
    rw [h]
  have hpres' : ∀ᵐ q ∂μ, ∀ j i, a q j i ≠ 0 → dot (T.source (z' (b' q)) j) (x i.val) =
      support (nodes xs) (T.source (z' (b' q)) j) := by
    filter_upwards [hpres, he'] with q hq heq
    simpa only [heq] using hq
  apply T.grid_finitelyCertified_ae x xs hx M μ b' z' hb' hz' hzi'
    (fun k => hunit k.val) hk' a ha hai hn hs hcontact hpres' hf' hc hm
  intro k hkn
  simp_rw [hi']
  exact hp k hkn


end Forest


namespace Forest
variable (T : Forest)

/-- A zero-mass certificate is available whenever a legal measurable
allocation is already given. -/
theorem certified_nonpos {n : ℕ} (x : ℕ → ℂ) (xs : List ℂ)
    (hx : xs = (List.range (n+1)).map x) {M : ℝ} (hm : M ≤ 0)
    (a : ℂ → Fin 3 → Fin (n+1) → ℝ)
    (ha : ∀ j i, Measurable (fun q => a q j i))
    (hn : ∀ q j i, 0 ≤ a q j i) (hs : ∀ q j, ∑ i, a q j i = 1)
    (hcontact : ∀ q j i, a q j i ≠ 0 → dot (T.source q j) (x i.val) =
      support (nodes xs) (T.source q j)) : T.Certified M xs := by
  refine ⟨n, x, hx, 0, inferInstance, ?_, ?_, a, ha, hn, hs, hcontact, ?_⟩
  · simpa [Measure.real] using hm
  · simp
  · intro k hk
    simp

end Forest

end Bellman.General








