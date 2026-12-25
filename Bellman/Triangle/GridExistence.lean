import Bellman.Triangle.GridAlmost
import Bellman.Triangle.Grid

open Set MeasureTheory Bellman.SO2 Bellman.Calibration
open scoped BigOperators
noncomputable section
namespace Bellman.General

namespace Forest
variable (T : Forest)

/-- Unit directions give integrable source vectors, also after a measurable
change of direction. -/
theorem integrable_source_comp {μ : Measure ℂ} [IsFiniteMeasure μ]
    (r : ℂ → ℂ) (hr : Measurable r) (hu : ∀ᵐ q ∂μ, ‖r q‖ = 1) (j : Fin 3) :
    Integrable (fun q => T.source (r q) j) μ := by
  have g (w : ℂ) : Integrable (fun q => r q * w) μ := by
    apply Integrable.mono' (integrable_const ‖w‖) (hr.mul measurable_const).aestronglyMeasurable
    filter_upwards [hu] with q hq
    simp [norm_mul,hq]
  fin_cases j
  exact g T.u
  exact g T.v
  exact g T.w

/-- Construct a finite measurable direction grid and a certificate from a
legal common allocation. The mass is reduced by the common mesh factor. -/
theorem finite_grid_exists {n : ℕ} (x : ℕ → ℂ) (xs : List ℂ)
    (hx : xs = (List.range (n+1)).map x) (M : ℝ)
    (μ : Measure ℂ) [IsFiniteMeasure μ] [NeZero μ]
    (hu : ∀ᵐ q ∂μ, ‖q‖ = 1) (hm : M ≤ μ.real univ)
    (a : ℂ → Fin 3 → Fin (n+1) → ℝ)
    (ha : ∀ j i, Measurable (fun q => a q j i))
    (hn : ∀ q j i, 0 ≤ a q j i) (hs : ∀ q j, ∑ i, a q j i = 1)
    (hcontact : ∀ q j i, a q j i ≠ 0 → dot (T.source q j) (x i.val) =
      support (nodes xs) (T.source q j))
    (hp : ∀ k < n, ‖∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter
      (fun i => i.val ≤ k), ∫ q, assigned (T.source q) (a q) i ∂μ‖ ≤ 1)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℂ → ℂ, Measurable r ∧ (range r).Finite ∧
      (∀ q, ‖r q‖ = 1) ∧
      (∀ᵐ q ∂μ, ‖q-r q‖ ≤ δ ∧ T.preserves (nodes xs) q (r q)) ∧
      T.Certified ((1+T.perimeter*μ.real univ*δ)⁻¹ * M) xs := by
  classical
  have e : (nodes xs).Nonempty := by
    refine ⟨x 0,?_⟩
    rw [hx]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.zero_lt_succ _),rfl⟩
  obtain ⟨r,hr,hrf,hgrid⟩ := T.grid (List.finite_toSet xs) e hd
  let r' : ℂ → ℂ := fun q => if ‖q‖ = 1 then r q else 1
  have hr' : Measurable r' :=
    Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const) hr measurable_const
  have hrf' : (range r').Finite := by
    apply (hrf.insert 1).subset
    rintro _ ⟨q,rfl⟩
    dsimp [r']
    split_ifs with h
    · exact mem_insert_of_mem _ (mem_range_self q)
    · exact mem_insert _ _
  have hu' (q : ℂ) : ‖r' q‖ = 1 := by
    by_cases h : ‖q‖ = 1
    · simpa [r',h] using (hgrid q h).1
    · simp [r',h]
  have hg : ∀ᵐ q ∂μ, ‖q-r' q‖ ≤ δ ∧ T.preserves (nodes xs) q (r' q) := by
    filter_upwards [hu] with q hq
    simpa [r',hq] using ⟨(hgrid q hq).2.1.le, (hgrid q hq).2.2⟩
  let κ := range r'
  letI : Fintype κ := hrf'.fintype
  letI : DiscreteMeasurableSpace κ := ⟨fun s => s.to_countable.measurableSet⟩
  let b : ℂ → κ := fun q => ⟨r' q, mem_range_self q⟩
  let z : κ → ℂ := Subtype.val
  have hb : Measurable b := hr'.subtype_mk
  have hz : Measurable z := measurable_subtype_coe
  have hzi : Function.Injective z := Subtype.val_injective
  have hunit (k : κ) : ‖z k‖ = 1 := by
    obtain ⟨q,hq⟩ := k.property
    simpa [z, ← hq] using hu' q
  have hpres : ∀ᵐ q ∂μ, ∀ j i, a q j i ≠ 0 →
      dot (T.source (z (b q)) j) (x i.val) = support (nodes xs) (T.source (z (b q)) j) := by
    filter_upwards [hg] with q hq j i hi
    exact hq.2 j (x i.val) (by
      rw [hx]
      exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩) (hcontact q j i hi)
  have ha1 (q : ℂ) (j : Fin 3) (i : Fin (n+1)) : a q j i ≤ 1 := by
    rw [← hs q j]
    exact Finset.single_le_sum (fun k _ => hn q j k) (Finset.mem_univ i)
  have hai (j : Fin 3) (i : Fin (n+1)) : Integrable (fun q => a q j i) μ := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (ha j i).aestronglyMeasurable
    filter_upwards [] with q
    simpa [Real.norm_eq_abs, abs_of_nonneg (hn q j i)] using ha1 q j i
  have hi (i : Fin (n+1)) : Integrable (fun q => assigned (T.source q) (a q) i) μ :=
    assigned_integrable _ _ (T.integrable_source_comp id measurable_id hu)
      ha hn ha1 i
  have hrint (i : Fin (n+1)) : Integrable (fun q => assigned (T.source (z (b q))) (a q) i) μ :=
    assigned_integrable _ _ (T.integrable_source_comp r' hr' (Filter.Eventually.of_forall hu'))
      ha hn ha1 i
  let c : ℝ := (1+T.perimeter*μ.real univ*δ)⁻¹
  have hper : 0 ≤ T.perimeter := by unfold perimeter; positivity
  have hc : 0 ≤ c := inv_nonneg.mpr (by positivity)
  have hmass : c * M ≤ c * μ.real univ := mul_le_mul_of_nonneg_left hm hc
  refine ⟨r',hr',hrf',hu',hg,?_⟩
  apply T.pruned_grid_certificate x xs hx (c*M) μ b z hb hz hzi hunit
    a ha hai hn hs hcontact hpres hrint hc hmass
  intro k hk
  exact T.normalized_mesh_prefix a (fun q => z (b q)) hn hs hi hrint hd.le
    (hg.mono fun q hq => hq.1) _ (hp k hk)


/-- Construct a finite measurable direction grid and a certificate from a
legal common allocation. The mass is reduced by the common mesh factor. -/
theorem finite_grid_exists_finitelyCertified {n : ℕ} (x : ℕ → ℂ) (xs : List ℂ)
    (hx : xs = (List.range (n+1)).map x) (M : ℝ)
    (μ : Measure ℂ) [IsFiniteMeasure μ] [NeZero μ]
    (hu : ∀ᵐ q ∂μ, ‖q‖ = 1) (hm : M ≤ μ.real univ)
    (a : ℂ → Fin 3 → Fin (n+1) → ℝ)
    (ha : ∀ j i, Measurable (fun q => a q j i))
    (hn : ∀ q j i, 0 ≤ a q j i) (hs : ∀ q j, ∑ i, a q j i = 1)
    (hcontact : ∀ q j i, a q j i ≠ 0 → dot (T.source q j) (x i.val) =
      support (nodes xs) (T.source q j))
    (hp : ∀ k < n, ‖∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter
      (fun i => i.val ≤ k), ∫ q, assigned (T.source q) (a q) i ∂μ‖ ≤ 1)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℂ → ℂ, Measurable r ∧ (range r).Finite ∧
      (∀ q, ‖r q‖ = 1) ∧
      (∀ᵐ q ∂μ, ‖q-r q‖ ≤ δ ∧ T.preserves (nodes xs) q (r q)) ∧
      T.FinitelyCertified ((1+T.perimeter*μ.real univ*δ)⁻¹ * M) xs := by
  classical
  have e : (nodes xs).Nonempty := by
    refine ⟨x 0,?_⟩
    rw [hx]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.zero_lt_succ _),rfl⟩
  obtain ⟨r,hr,hrf,hgrid⟩ := T.grid (List.finite_toSet xs) e hd
  let r' : ℂ → ℂ := fun q => if ‖q‖ = 1 then r q else 1
  have hr' : Measurable r' :=
    Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const) hr measurable_const
  have hrf' : (range r').Finite := by
    apply (hrf.insert 1).subset
    rintro _ ⟨q,rfl⟩
    dsimp [r']
    split_ifs with h
    · exact mem_insert_of_mem _ (mem_range_self q)
    · exact mem_insert _ _
  have hu' (q : ℂ) : ‖r' q‖ = 1 := by
    by_cases h : ‖q‖ = 1
    · simpa [r',h] using (hgrid q h).1
    · simp [r',h]
  have hg : ∀ᵐ q ∂μ, ‖q-r' q‖ ≤ δ ∧ T.preserves (nodes xs) q (r' q) := by
    filter_upwards [hu] with q hq
    simpa [r',hq] using ⟨(hgrid q hq).2.1.le, (hgrid q hq).2.2⟩
  let κ := range r'
  letI : Fintype κ := hrf'.fintype
  letI : DiscreteMeasurableSpace κ := ⟨fun s => s.to_countable.measurableSet⟩
  let b : ℂ → κ := fun q => ⟨r' q, mem_range_self q⟩
  let z : κ → ℂ := Subtype.val
  have hb : Measurable b := hr'.subtype_mk
  have hz : Measurable z := measurable_subtype_coe
  have hzi : Function.Injective z := Subtype.val_injective
  have hunit (k : κ) : ‖z k‖ = 1 := by
    obtain ⟨q,hq⟩ := k.property
    simpa [z, ← hq] using hu' q
  have hpres : ∀ᵐ q ∂μ, ∀ j i, a q j i ≠ 0 →
      dot (T.source (z (b q)) j) (x i.val) = support (nodes xs) (T.source (z (b q)) j) := by
    filter_upwards [hg] with q hq j i hi
    exact hq.2 j (x i.val) (by
      rw [hx]
      exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩) (hcontact q j i hi)
  have ha1 (q : ℂ) (j : Fin 3) (i : Fin (n+1)) : a q j i ≤ 1 := by
    rw [← hs q j]
    exact Finset.single_le_sum (fun k _ => hn q j k) (Finset.mem_univ i)
  have hai (j : Fin 3) (i : Fin (n+1)) : Integrable (fun q => a q j i) μ := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (ha j i).aestronglyMeasurable
    filter_upwards [] with q
    simpa [Real.norm_eq_abs, abs_of_nonneg (hn q j i)] using ha1 q j i
  have hi (i : Fin (n+1)) : Integrable (fun q => assigned (T.source q) (a q) i) μ :=
    assigned_integrable _ _ (T.integrable_source_comp id measurable_id hu)
      ha hn ha1 i
  have hrint (i : Fin (n+1)) : Integrable (fun q => assigned (T.source (z (b q))) (a q) i) μ :=
    assigned_integrable _ _ (T.integrable_source_comp r' hr' (Filter.Eventually.of_forall hu'))
      ha hn ha1 i
  let c : ℝ := (1+T.perimeter*μ.real univ*δ)⁻¹
  have hper : 0 ≤ T.perimeter := by unfold perimeter; positivity
  have hc : 0 ≤ c := inv_nonneg.mpr (by positivity)
  have hmass : c * M ≤ c * μ.real univ := mul_le_mul_of_nonneg_left hm hc
  refine ⟨r',hr',hrf',hu',hg,?_⟩
  apply T.pruned_grid_finitelyCertified x xs hx (c*M) μ b z hb hz hzi hunit
    a ha hai hn hs hcontact hpres hrint hc hmass
  intro k hk
  exact T.normalized_mesh_prefix a (fun q => z (b q)) hn hs hi hrint hd.le
    (hg.mono fun q hq => hq.1) _ (hp k hk)


/-- The pushforward is concentrated on the finite set of representatives. -/
theorem finite_pushforward_support (μ : Measure ℂ) (r : ℂ → ℂ)
    (hr : Measurable r) (hf : (range r).Finite) :
    (μ.map r) (range r)ᶜ = 0 := by
  rw [Measure.map_apply hr hf.measurableSet.compl]
  have h : r ⁻¹' (range r)ᶜ = ∅ := by
    ext q
    simp
  rw [h, measure_empty]

end Forest
end Bellman.General


