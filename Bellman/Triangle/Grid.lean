import Bellman.Triangle.Mesh
open Set Bellman.SO2 Filter Topology MeasureTheory
noncomputable section
namespace Bellman.General

theorem choose_cell (U : ℂ → Set ℂ) (hm : ∀ q, MeasurableSet (U q)) (s : Finset ℂ) :
    ∃ r : ℂ → ℂ, Measurable r ∧ (range r).Finite ∧
      ∀ x ∈ ⋃ q ∈ s, U q, r x ∈ s ∧ x ∈ U (r x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,measurable_const,by simp,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨r,hr,hf,hs⟩ := ih
    refine ⟨fun x => if x ∈ U a then a else r x,Measurable.ite (hm a) measurable_const hr,
      (hf.insert a).subset ?_,?_⟩
    · rintro _ ⟨x,rfl⟩
      dsimp only
      split_ifs
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_range_self _)
    · intro x hx
      by_cases b : x ∈ U a
      · simp [b]
      simp only [if_neg b]
      have e : x ∈ ⋃ q ∈ s, U q := by simpa [b] using hx
      exact ⟨Finset.mem_insert_of_mem (hs x e).1,(hs x e).2⟩

namespace Forest
variable (T : Forest)

def preserves (S : Set ℂ) (x y : ℂ) := ∀ j, ∀ p ∈ S,
  dot (T.source x j) p = support S (T.source x j) →
  dot (T.source y j) p = support S (T.source y j)

theorem contact_neighborhood {S : Set ℂ} (hs : S.Finite) (e : S.Nonempty) (q : ℂ) :
    ∀ᶠ x in 𝓝 q, T.preserves S x q := by
  unfold preserves
  apply eventually_all.mpr
  intro j
  apply (eventually_all_finite hs).mpr
  intro p _
  have cont : Continuous (fun x => T.source x j) := by
    fin_cases j <;> simp [source] <;> fun_prop
  by_cases h : dot (T.source q j) p = support S (T.source q j)
  · exact Eventually.of_forall fun _ _ => h
  have d : Continuous (fun x => dot (T.source x j) p) := by unfold dot; fun_prop
  have c := (support_cont hs.isCompact e).comp cont
  have a : ∀ᶠ x in 𝓝 q, dot (T.source x j) p ≠ support S (T.source x j) :=
    (isClosed_eq d c).isOpen_compl.eventually_mem h
  exact a.mono fun _ hn eq => (hn eq).elim

/-- A common finite direction grid for the three sources. Every contact in
a cell remains a contact at its representative. The chosen cell decomposition
can be finer than the angle events. -/
theorem grid {S : Set ℂ} (hs : S.Finite) (e : S.Nonempty) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℂ → ℂ, Measurable r ∧ (range r).Finite ∧
    ∀ x : ℂ, ‖x‖ = 1 → ‖r x‖ = 1 ∧ ‖x-r x‖ < δ ∧ T.preserves S x (r x) := by
  let U (q : ℂ) := interior {x | ‖x-q‖ < δ ∧ T.preserves S x q}
  have u (q : ℂ) : U q ∈ 𝓝 q := by
    apply IsOpen.mem_nhds isOpen_interior
    rw [mem_interior_iff_mem_nhds]
    have b : ∀ᶠ x in 𝓝 q, ‖x-q‖ < δ := by
      simpa only [Metric.ball,dist_eq_norm] using Metric.ball_mem_nhds q hd
    exact b.and (T.contact_neighborhood hs e q)
  obtain ⟨s,hsub,hcov⟩ := (isCompact_sphere (0:ℂ) 1).elim_nhds_subcover U
    (fun q _ => u q)
  obtain ⟨r,hr,hf,b⟩ := choose_cell U (fun _ => isOpen_interior.measurableSet) s
  refine ⟨r,hr,hf,fun x hx => ?_⟩
  obtain ⟨i,j⟩ := b x (hcov (by simpa using hx))
  have h : x ∈ {z | ‖z-r x‖ < δ ∧ T.preserves S z (r x)} := interior_subset j
  exact ⟨by simpa using hsub (r x) i,h⟩

theorem protected_grid {S : Set ℂ} (hs : S.Finite) (e : S.Nonempty) {δ : ℝ} (hd : 0 < δ)
    {A : Set ℂ} (ha : MeasurableSet A) :
    ∃ r : ℂ → ℂ, Measurable r ∧ (r '' Aᶜ).Finite ∧ EqOn r id A ∧
    ∀ x : ℂ, ‖x‖ = 1 → ‖r x‖ = 1 ∧ ‖x-r x‖ < δ ∧ T.preserves S x (r x) := by
  classical
  obtain ⟨r,hr,hf,b⟩ := T.grid hs e hd
  refine ⟨A.piecewise id r,Measurable.piecewise ha measurable_id hr,hf.subset ?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    simp only [Set.piecewise,if_neg (show x ∉ A from hx)]
    exact mem_range_self _
  · intro x hx; simp [hx]
  · intro x hx
    by_cases c : x ∈ A
    · simp [c,hx,hd,preserves]
    · simpa [c] using b x hx

theorem grid_mass (μ : Measure ℂ) {r : ℂ → ℂ} (hr : Measurable r) :
    (μ.map r) univ = μ univ := by rw [Measure.map_apply hr MeasurableSet.univ,preimage_univ]
end Forest
end Bellman.General
