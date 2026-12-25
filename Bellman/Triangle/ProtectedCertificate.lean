import Bellman.Triangle.AngularRepresentatives
import Bellman.Triangle.MeshTotal

open Set MeasureTheory Bellman.SO2 Bellman.Calibration
open scoped BigOperators
noncomputable section
namespace Bellman.General
namespace Forest
variable (T : Forest)

/-- A protected finite pushforward with its actual allocation. -/
theorem protected_finite_witness {n : ℕ} (x : ℕ → ℂ) (xs : List ℂ)
    (hx : xs = (List.range (n+1)).map x)
    (μ : Measure ℂ) [IsFiniteMeasure μ] [NeZero μ]
    {A : Set ℂ} (f : ℂ → ℂ) (hf : Measurable f) (hfin : (range f).Finite)
    (hfix : EqOn f id A) (hout : ∀ q ∉ A, f q ∉ A)
    (hu : ∀ᵐ q ∂μ, ‖f q‖ = 1)
    (hpos : ∀ p ∈ A, μ.real {p} ≠ 0)
    (a : ℂ → Fin 3 → Fin (n+1) → ℝ)
    (ha : ∀ j i, Measurable (fun q => a q j i))
    (hai : ∀ j i, Integrable (fun q => a q j i) μ)
    (hn : ∀ q j i, 0 ≤ a q j i) (hs : ∀ q j, ∑ i, a q j i = 1)
    (hcontact : ∀ q j i, a q j i ≠ 0 → dot (T.source q j) (x i.val) =
      support (nodes xs) (T.source q j))
    (hpres : ∀ᵐ q ∂μ, ∀ j i, a q j i ≠ 0 → dot (T.source (f q) j) (x i.val) =
      support (nodes xs) (T.source (f q) j))
    (hi : ∀ i, Integrable (fun q => assigned (T.source q) (a q) i) μ)
    (hif : ∀ i, Integrable (fun q => assigned (T.source (f q)) (a q) i) μ)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : ∀ᵐ q ∂μ, ‖q-f q‖ ≤ δ)
    (hp : ∀ k < n, ‖∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter
      (fun i => i.val ≤ k), ∫ q, assigned (T.source q) (a q) i ∂μ‖ ≤ 1) :
    let c := (1+T.perimeter*μ.real univ*δ)⁻¹
    let ν := ENNReal.ofReal c • μ.map f
    IsFiniteMeasure ν ∧ (∃ s : Finset ℂ, ν (↑s : Set ℂ)ᶜ = 0) ∧
      ν.real univ = c * μ.real univ ∧ (∀ᵐ q ∂ν, ‖q‖ = 1) ∧
    ∃ a' : ℂ → Fin 3 → Fin (n+1) → ℝ,
      (∀ j i, Measurable (fun q => a' q j i)) ∧
      (∀ q j i, 0 ≤ a' q j i) ∧ (∀ q j, ∑ i, a' q j i = 1) ∧
      (∀ q j i, a' q j i ≠ 0 → dot (T.source q j) (x i.val) =
        support (nodes xs) (T.source q j)) ∧
      (∀ k < n, ‖∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter
        (fun i => i.val ≤ k), ∫ q, assigned (T.source q) (a' q) i ∂ν‖ ≤ 1) ∧
      (∀ p ∈ A, ν {p} = ENNReal.ofReal c * μ {p} ∧ a' p = a p) ∧
      (∀ i, (∫ q, assigned (T.source q) (a' q) i ∂ν) =
        c • (∫ q, assigned (T.source (f q)) (a q) i ∂μ)) ∧
      (∑ i, ‖(∫ q, assigned (T.source q) (a q) i ∂μ) -
        ∫ q, assigned (T.source (f q)) (a q) i ∂μ‖) ≤ T.perimeter*μ.real univ*δ ∧
      (∀ s : Finset (Fin (n+1)), ‖∑ i ∈ s, ∫ q, assigned (T.source q) (a q) i ∂μ‖ ≤ 1 →
        ‖(∑ i ∈ s, ∫ q, assigned (T.source q) (a' q) i ∂ν) -
          ∑ i ∈ s, ∫ q, assigned (T.source q) (a q) i ∂μ‖ ≤ 2*(T.perimeter*μ.real univ*δ)) ∧
      (∀ s : Finset (Fin (n+1)), ‖(∑ i ∈ s, ∫ q, assigned (T.source q) (a q) i ∂μ) -
        ∑ i ∈ s, ∫ q, assigned (T.source (f q)) (a q) i ∂μ‖ ≤ T.perimeter*μ.real univ*δ) := by
  classical
  dsimp only
  let c := (1+T.perimeter*μ.real univ*δ)⁻¹
  have hper : 0 ≤ T.perimeter := by unfold perimeter; positivity
  have hc : 0 ≤ c := inv_nonneg.mpr (by positivity)
  let κ := range f
  letI : Fintype κ := hfin.fintype
  letI : DiscreteMeasurableSpace κ := ⟨fun s => s.to_countable.measurableSet⟩
  let b : ℂ → κ := fun q => ⟨f q, mem_range_self q⟩
  have hb : Measurable b := hf.subtype_mk
  obtain ⟨b',hb',hk',he⟩ := prune_grid μ b hb
  let κ' := {k : κ // μ.real (b ⁻¹' {k}) ≠ 0}
  let z : κ' → ℂ := fun k => k.val.val
  have hz : Measurable z := measurable_subtype_coe.comp measurable_subtype_coe
  have hzi : Function.Injective z := Subtype.val_injective.comp Subtype.val_injective
  have he' : ∀ᵐ q ∂μ, z (b' q) = f q := he.mono fun q h => congrArg Subtype.val h
  have hw : (μ.map b').map z = μ.map f := by
    rw [Measure.map_map hz hb']
    exact Measure.map_congr he'
  let ν := ENNReal.ofReal c • μ.map f
  have hν : IsFiniteMeasure ν := by
    constructor
    simp [ν, Measure.smul_apply, ENNReal.mul_lt_top]
  letI := hν
  have hmass : ν.real univ = c * μ.real univ := by
    dsimp [ν]
    rw [(scaled_mass_integral _ (fun _ : ℂ => (0:ℂ)) hc).1]
    simp [Measure.real, Measure.map_apply hf MeasurableSet.univ]
  have hunit : ∀ᵐ q ∂ν, ‖q‖ = 1 := by
    dsimp [ν]
    apply Measure.ae_smul_measure
    exact (ae_map_iff hf.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)).2 hu
  have hsupp : ∃ s : Finset ℂ, ν (↑s : Set ℂ)ᶜ = 0 := by
    refine ⟨hfin.toFinset, ?_⟩
    have he0 : f ⁻¹' (range f)ᶜ = ∅ := by ext q; simp
    dsimp [ν]
    rw [Set.Finite.coe_toFinset]
    simp [Measure.smul_apply, Measure.map_apply hf hfin.measurableSet.compl, he0]
  let B := fun k j i => cellAverage μ b' k (fun q => a q j i)
  let a' := gridLift z B a
  have ha' : ∀ j i, Measurable (fun q => a' q j i) := gridLift_measurable z B a ha
  have hn' : ∀ q j i, 0 ≤ a' q j i := by
    intro q j i
    by_cases h : q ∈ range z
    · obtain ⟨k,rfl⟩ := h
      dsimp only [a']
      rw [gridLift_at z hzi]
      exact cellAverage_nonneg μ b' (fun q => hn q j i) _
    · simpa [a',gridLift,h] using hn q j i
  have hs' : ∀ q j, ∑ i, a' q j i = 1 := by
    intro q j
    by_cases h : q ∈ range z
    · obtain ⟨k,rfl⟩ := h
      simp only [a',gridLift_at z hzi]
      exact cellAverage_sum μ b' (fun i q => a q j i) (hai j) (fun q => hs q j) (hk' k)
    · simpa [a',gridLift,h] using hs q j
  have hcontact' : ∀ q j i, a' q j i ≠ 0 → dot (T.source q j) (x i.val) =
      support (nodes xs) (T.source q j) := by
    intro q j i hq
    by_cases h : q ∈ range z
    · obtain ⟨k,rfl⟩ := h
      have hk : cellAverage μ b' k (fun q => a q j i) ≠ 0 := by
        simpa only [a',gridLift_at z hzi] using hq
      apply cellAverage_contact_ae μ b' hb' (p := _) _ hk
      filter_upwards [hpres, he'] with q hq heq heq' haqi
      have := hq j i haqi
      rw [← heq, heq'] at this
      exact this
    · exact hcontact q j i (by simpa [a',gridLift,h] using hq)
  have hfi (i) : Integrable (fun q => assigned (T.source (z (b' q))) (a q) i) μ := by
    apply (hif i).congr
    filter_upwards [he'] with q hq
    rw [hq]
  have heint (i) :
      (∫ q, assigned (T.source q) (a' q) i ∂ν) =
        c • (∫ q, assigned (T.source (f q)) (a q) i ∂μ) := by
    dsimp only [ν]
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc, ← hw]
    dsimp only [a',B]
    rw [gridLift_integral T μ b' z hb' hz hzi a ha hai hk' hfi i]
    congr 1
    apply integral_congr_ae
    filter_upwards [he'] with q hq
    rw [hq]
  have hp' : ∀ k < n, ‖∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter
      (fun i => i.val ≤ k), ∫ q, assigned (T.source q) (a' q) i ∂ν‖ ≤ 1 := by
    intro k hk
    simp_rw [heint]
    rw [← Finset.smul_sum]
    exact T.normalized_mesh_prefix a f hn hs hi hif hd hd' _ (hp k hk)
  have hprot : ∀ p ∈ A, ν {p} = ENNReal.ofReal c * μ {p} ∧ a' p = a p := by
    intro p hp
    have hp' : p ∈ range f := ⟨p,hfix hp⟩
    let u : κ := ⟨p,hp'⟩
    have hbu : b ⁻¹' {u} = {p} := by
      ext q
      change (b q = u) ↔ q = p
      rw [Subtype.ext_iff]
      change f q = p ↔ q = p
      have h := protected_fiber hfix hout hp
      exact (show q ∈ f ⁻¹' {p} ↔ q ∈ ({p} : Set ℂ) by rw [h])
    let k : κ' := ⟨u,by rw [hbu]; exact hpos p hp⟩
    have hzk : z k = p := rfl
    have hset : (b' ⁻¹' {k}) =ᵐ[μ] ({p} : Set ℂ) := by
      filter_upwards [he] with q hq
      change (b' q = k) = (q = p)
      apply propext
      constructor
      · intro h
        have : b q = u := hq.symm.trans (congrArg Subtype.val h)
        exact mem_singleton_iff.mp (show q ∈ ({p} : Set ℂ) from hbu ▸ this)
      · intro h
        apply Subtype.ext
        rw [hq]
        have : q ∈ b ⁻¹' {u} := hbu.symm ▸ (show q ∈ ({p} : Set ℂ) from h)
        exact mem_singleton_iff.mp this
    have hav (j : Fin 3) (i : Fin (n+1)) : B k j i = a p j i := by
      dsimp only [B, cellAverage]
      rw [measureReal_congr hset, setIntegral_congr_set hset, integral_singleton]
      simp only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hpos p hp), one_mul]
    refine ⟨?_,?_⟩
    · dsimp only [ν]
      rw [Measure.smul_apply, Measure.map_apply hf (measurableSet_singleton p),
        protected_fiber hfix hout hp]
      rfl
    · rw [← hzk]
      dsimp only [a']
      rw [gridLift_at z hzi]
      funext j i
      simpa [hzk] using hav j i
  refine ⟨hν,hsupp,hmass,hunit,a',ha',hn',hs',hcontact',hp',hprot,heint,
    T.mesh_total a f hn hs hi hif hd',?_,T.mesh_prefix a f hn hs hi hif hd'⟩
  intro s h
  change ‖(∑ i ∈ s, ∫ q, assigned (T.source q) (a' q) i ∂ν) - _‖ ≤ _
  simp_rw [heint]
  rw [← Finset.smul_sum]
  apply normalized_force_error (mul_nonneg (mul_nonneg hper (by positivity)) hd) h
  rw [norm_sub_rev]
  exact T.mesh_prefix a f hn hs hi hif hd' s


/-- Obtain a separated protected grid and its finite certificate directly
from the original common allocation. -/
theorem exists_protected_finite_witness {n : ℕ} (x : ℕ → ℂ) (xs : List ℂ)
    (hx : xs = (List.range (n+1)).map x)
    (μ : Measure ℂ) [IsFiniteMeasure μ] [NeZero μ]
    (hu : ∀ᵐ q ∂μ, ‖q‖ = 1)
    {A : Set ℂ} (hA : A.Finite) (hpos : ∀ p ∈ A, μ.real {p} ≠ 0)
    (a : ℂ → Fin 3 → Fin (n+1) → ℝ)
    (ha : ∀ j i, Measurable (fun q => a q j i))
    (hn : ∀ q j i, 0 ≤ a q j i) (hs : ∀ q j, ∑ i, a q j i = 1)
    (hcontact : ∀ q j i, a q j i ≠ 0 → dot (T.source q j) (x i.val) =
      support (nodes xs) (T.source q j))
    (hp : ∀ k < n, ‖∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter
      (fun i => i.val ≤ k), ∫ q, assigned (T.source q) (a q) i ∂μ‖ ≤ 1)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ f : ℂ → ℂ, Measurable f ∧ (range f).Finite ∧ EqOn f id A ∧
      (∀ q ∉ A, f q ∉ A) ∧
      (∀ q, ‖q‖ = 1 → ‖f q‖ = 1 ∧ ‖q-f q‖ < δ ∧ T.preserves (nodes xs) q (f q)) ∧
      T.AngularMesh (nodes xs) f δ ∧
      (let c := (1+T.perimeter*μ.real univ*δ)⁻¹
          let ν := ENNReal.ofReal c • μ.map f
          IsFiniteMeasure ν ∧ (∃ s : Finset ℂ, ν (↑s : Set ℂ)ᶜ = 0) ∧
            ν.real univ = c * μ.real univ ∧ (∀ᵐ q ∂ν, ‖q‖ = 1) ∧
          ∃ a' : ℂ → Fin 3 → Fin (n+1) → ℝ,
            (∀ j i, Measurable (fun q => a' q j i)) ∧
            (∀ q j i, 0 ≤ a' q j i) ∧ (∀ q j, ∑ i, a' q j i = 1) ∧
            (∀ q j i, a' q j i ≠ 0 → dot (T.source q j) (x i.val) =
              support (nodes xs) (T.source q j)) ∧
            (∀ k < n, ‖∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter
              (fun i => i.val ≤ k), ∫ q, assigned (T.source q) (a' q) i ∂ν‖ ≤ 1) ∧
            (∀ p ∈ A, ν {p} = ENNReal.ofReal c * μ {p} ∧ a' p = a p) ∧
            (∀ i, (∫ q, assigned (T.source q) (a' q) i ∂ν) =
              c • (∫ q, assigned (T.source (f q)) (a q) i ∂μ)) ∧
            (∑ i, ‖(∫ q, assigned (T.source q) (a q) i ∂μ) -
              ∫ q, assigned (T.source (f q)) (a q) i ∂μ‖) ≤ T.perimeter*μ.real univ*δ ∧
            (∀ s : Finset (Fin (n+1)), ‖∑ i ∈ s, ∫ q, assigned (T.source q) (a q) i ∂μ‖ ≤ 1 →
              ‖(∑ i ∈ s, ∫ q, assigned (T.source q) (a' q) i ∂ν) -
                ∑ i ∈ s, ∫ q, assigned (T.source q) (a q) i ∂μ‖ ≤ 2*(T.perimeter*μ.real univ*δ)) ∧
            (∀ s : Finset (Fin (n+1)), ‖(∑ i ∈ s, ∫ q, assigned (T.source q) (a q) i ∂μ) -
              ∑ i ∈ s, ∫ q, assigned (T.source (f q)) (a q) i ∂μ‖ ≤ T.perimeter*μ.real univ*δ)) := by
  classical
  have he : (nodes xs).Nonempty := by
    refine ⟨x 0,?_⟩
    rw [hx]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.zero_lt_succ _),rfl⟩
  obtain ⟨f,hf,hfin,hfix,hout,hmesh⟩ :=
    T.angular_grid (List.finite_toSet xs) he hA hd
  have hgrid (q : ℂ) (hq : ‖q‖ = 1) :
      ‖f q‖ = 1 ∧ ‖q-f q‖ < δ ∧ T.preserves (nodes xs) q (f q) := by
    obtain ⟨hu,_,hd,hp,_⟩ := hmesh.2.2 q hq
    exact ⟨hu,hd,hp⟩
  have hu' : ∀ᵐ q ∂μ, ‖f q‖ = 1 := hu.mono fun q hq => (hgrid q hq).1
  have hg : ∀ᵐ q ∂μ, ‖q-f q‖ ≤ δ := hu.mono fun q hq => (hgrid q hq).2.1.le
  have hpres : ∀ᵐ q ∂μ, ∀ j i, a q j i ≠ 0 → dot (T.source (f q) j) (x i.val) =
      support (nodes xs) (T.source (f q) j) := by
    filter_upwards [hu] with q hq j i hi
    apply (hgrid q hq).2.2 j (x i.val) _ (hcontact q j i hi)
    rw [hx]
    exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩
  have ha1 (q : ℂ) (j : Fin 3) (i : Fin (n+1)) : a q j i ≤ 1 := by
    rw [← hs q j]
    exact Finset.single_le_sum (fun k _ => hn q j k) (Finset.mem_univ i)
  have hai (j : Fin 3) (i : Fin (n+1)) : Integrable (fun q => a q j i) μ := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (ha j i).aestronglyMeasurable
    filter_upwards [] with q
    simpa [Real.norm_eq_abs, abs_of_nonneg (hn q j i)] using ha1 q j i
  have hi (i : Fin (n+1)) : Integrable (fun q => assigned (T.source q) (a q) i) μ :=
    assigned_integrable _ _ (T.integrable_source_comp id measurable_id hu) ha hn ha1 i
  have hif (i : Fin (n+1)) : Integrable (fun q => assigned (T.source (f q)) (a q) i) μ :=
    assigned_integrable _ _ (T.integrable_source_comp f hf hu') ha hn ha1 i
  exact ⟨f,hf,hfin,hfix,hout,hgrid,hmesh,T.protected_finite_witness x xs hx μ f hf
    hfin hfix hout hu' hpos a ha hai hn hs hcontact hpres hi hif hd.le hg hp⟩


/-- The protected finite witness gives a finite certificate at the
commonly rescaled mass. -/
theorem exists_protected_finitelyCertified {n : ℕ} (x : ℕ → ℂ) (xs : List ℂ)
    (hx : xs = (List.range (n+1)).map x)
    (μ : Measure ℂ) [IsFiniteMeasure μ] [NeZero μ]
    (hu : ∀ᵐ q ∂μ, ‖q‖ = 1)
    {M : ℝ} (hm : M ≤ μ.real univ)
    {A : Set ℂ} (hA : A.Finite) (hpos : ∀ p ∈ A, μ.real {p} ≠ 0)
    (a : ℂ → Fin 3 → Fin (n+1) → ℝ)
    (ha : ∀ j i, Measurable (fun q => a q j i))
    (hn : ∀ q j i, 0 ≤ a q j i) (hs : ∀ q j, ∑ i, a q j i = 1)
    (hcontact : ∀ q j i, a q j i ≠ 0 → dot (T.source q j) (x i.val) =
      support (nodes xs) (T.source q j))
    (hp : ∀ k < n, ‖∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter
      (fun i => i.val ≤ k), ∫ q, assigned (T.source q) (a q) i ∂μ‖ ≤ 1)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ f : ℂ → ℂ, Measurable f ∧ (range f).Finite ∧ EqOn f id A ∧
      (∀ q ∉ A, f q ∉ A) ∧
      T.FinitelyCertified (((1+T.perimeter*μ.real univ*δ)⁻¹)*M) xs := by
  classical
  obtain ⟨f,hf,hfin,hfix,hout,hgrid,_,hcert⟩ :=
    T.exists_protected_finite_witness x xs hx μ hu hA hpos a ha hn hs hcontact hp hd
  dsimp only at hcert
  obtain ⟨hν,hsupp,hmass,hunit,a',ha',hn',hs',hcont',hp',_,_⟩ := hcert
  refine ⟨f,hf,hfin,hfix,hout,?_⟩
  have hc : 0 ≤ (1+T.perimeter*μ.real univ*δ)⁻¹ := by
    have hper : 0 ≤ T.perimeter := by unfold perimeter; positivity
    exact inv_nonneg.mpr (by positivity)
  exact ⟨n,x,hx,_,hν,hsupp,hmass ▸ (mul_le_mul_of_nonneg_left hm hc),
    hunit,a',ha',hn',hs',hcont',hp'⟩

end Forest
end Bellman.General


