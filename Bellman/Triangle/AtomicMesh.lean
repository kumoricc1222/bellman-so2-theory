import Bellman.Triangle.ProtectedCertificate
import Bellman.Triangle.CutApprox

open Set MeasureTheory Bellman.SO2 Bellman.Certification
noncomputable section
namespace Bellman.General.Forest

/-- Splitting off every atom permits finite image on the nonatomic part.
Each atomic fiber, its mass and any coefficient are unchanged. -/
theorem all_atoms_grid (T : Forest) {S : Set ℂ} (hs : S.Finite) (he : S.Nonempty)
    (μ : Measure ℂ) [IsFiniteMeasure μ] {δ : ℝ} (hd : 0 < δ) :
    ∃ f : ℂ → ℂ, Measurable f ∧ (f '' (atoms μ)ᶜ).Finite ∧
      EqOn f id (atoms μ) ∧ (∀ q ∉ atoms μ, f q ∉ atoms μ) ∧
      (∀ p ∈ atoms μ, f ⁻¹' {p} = {p} ∧ (μ.map f) {p} = μ {p} ∧
        ∀ a : ℂ → ℝ, cellAverage μ f p a = a p) ∧
      (∀ q, ‖q‖ = 1 → ‖f q‖ = 1 ∧ ‖q-f q‖ < δ ∧
        T.preserves S q (f q) ∧ T.preserves S (f q) q) ∧
      (∃ E : Set ℝ, E.Finite ∧ Complex.arg '' T.schedule S ⊆ E ∧
        ∀ q r : ℂ, ‖q‖ = 1 → ‖r‖ = 1 → q ∉ atoms μ → r ∉ atoms μ →
          (f q = f r ↔ sameWindow E q.arg r.arg) ∧ (f q = f r → |q.arg-r.arg| < δ)) := by
  obtain ⟨E,hE,ev,width⟩ := window_width hd _ ((T.finite_schedule hs).image Complex.arg)
  obtain ⟨f,hf,fin,fix,out,unit,keys⟩ := window_representatives hE (countable_atoms μ)
  refine ⟨f,hf,fin,fix,out,?_,?_,E,hE,ev,?_⟩
  · intro p hp
    have pos : μ.real {p} ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ _)).mpr
      (ne_of_gt (show 0 < μ {p} from hp))
    exact ⟨protected_fiber fix out hp,protected_atom_mass hf fix out μ hp,
      protected_atom_average fix out μ hp pos⟩
  · intro q hq
    obtain ⟨hu,k⟩ := unit q hq
    refine ⟨hu,?_,T.window_contacts hs he ev hq hu k,T.window_contacts hs he ev hu hq k.symm⟩
    have h : ‖q - f q‖ ≤ |q.arg - (f q).arg| := by
      simpa [arcAt,dist_eq_norm,angle_of_unit hq,angle_of_unit hu] using
        dist_arcAt_le 0 1 (f q).arg q.arg
    exact h.trans_lt (width _ q.arg_mem_Ioc _ k)
  · intro q r hq hr aq ar
    have imp (eq : f q = f r) : sameWindow E q.arg r.arg := by
      intro c hc
      have a := (unit q hq).2 c hc
      rw [eq] at a
      have b := (unit r hr).2 c hc
      exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
    exact ⟨⟨imp,keys q r hq hr aq ar⟩,fun eq => width _ q.arg_mem_Ioc _ (imp eq)⟩

/-- A finite-support approximation can protect any prescribed finite
subset and leave arbitrarily small total unprotected atomic mass.
The positivity clause supplies the hypotheses of the actual finite witness. -/
theorem finite_protection (μ : Measure ℂ) [IsFiniteMeasure μ]
    {A : Set ℂ} (ha : A.Finite) (sub : A ⊆ atoms μ)
    {ε : ENNReal} (hε : 0 < ε) :
    ∃ B : Set ℂ, B.Finite ∧ A ⊆ B ∧ B ⊆ atoms μ ∧
      μ (atoms μ \ B) < ε ∧ ∀ p ∈ B, μ.real {p} ≠ 0 := by
  obtain ⟨F,hf,err⟩ := finite_atomic_tail μ hε
  have s : A ∪ (↑F : Set ℂ) ⊆ atoms μ := union_subset sub hf
  refine ⟨_,ha.union F.finite_toSet,subset_union_left,s,
    (measure_mono (diff_subset_diff_right subset_union_right)).trans_lt err,?_⟩
  intro p hp
  exact (measureReal_ne_zero_iff (measure_ne_top μ _)).mpr
    (ne_of_gt (show 0 < μ {p} from s hp))

/-- This is the obstruction to requiring both finite support and
retention of infinitely many distinct positive atom locations. -/
theorem no_finite_support_all_atoms {μ ν : Measure ℂ} (h : (atoms μ).Infinite)
    (keep : ∀ p ∈ atoms μ, 0 < ν {p}) (s : Finset ℂ) : ν (↑s : Set ℂ)ᶜ ≠ 0 := by
  intro e
  apply h
  apply s.finite_toSet.subset
  intro p hp
  by_contra hn
  exact not_le_of_gt (keep p hp) ((measure_mono (singleton_subset_iff.mpr
    (show p ∈ (↑s : Set ℂ)ᶜ from hn))).trans_eq e)

end Bellman.General.Forest

