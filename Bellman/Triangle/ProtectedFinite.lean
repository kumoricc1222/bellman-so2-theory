import Bellman.Triangle.GridExistence
import Bellman.Triangle.Grid

open Set MeasureTheory Bellman.SO2
noncomputable section
namespace Bellman.General

namespace Forest
variable (T : Forest)

/-- A finite grid fixing each protected point and with no other points
mapped into the protected set. Contact patterns refine the initial grid. -/
theorem separated_protected_grid {S A : Set ℂ}
    (hs : S.Finite) (he : S.Nonempty) (hA : A.Finite) {δ : ℝ} (hd : 0 < δ) :
    ∃ f : ℂ → ℂ, Measurable f ∧ (range f).Finite ∧ EqOn f id A ∧
      (∀ q ∉ A, f q ∉ A) ∧
      ∀ q, ‖q‖ = 1 → ‖f q‖ = 1 ∧ ‖q-f q‖ < δ ∧ T.preserves S q (f q) := by
  classical
  obtain ⟨r,hr,hrf,hgrid⟩ := T.grid hs he (half_pos hd)
  letI : Fintype S := hs.fintype
  let κ := range r
  letI : Fintype κ := hrf.fintype
  letI : DiscreteMeasurableSpace κ := ⟨fun s => s.to_countable.measurableSet⟩
  let P := Fin 3 → S → Bool
  letI : DiscreteMeasurableSpace P := inferInstance
  let pat : ℂ → P := fun q j p =>
    if dot (T.source q j) p.val = support S (T.source q j) then true else false
  have hpat : Measurable pat := by
    apply measurable_pi_lambda
    intro j
    apply measurable_pi_lambda
    intro p
    have h : Continuous (fun q : ℂ => T.source q j) := by
      fin_cases j <;> simp [source] <;> fun_prop
    have h' : Continuous (fun q : ℂ => dot (T.source q j) p.val) := by
      unfold dot; fun_prop
    exact Measurable.ite (measurableSet_eq_fun h'.measurable
      ((support_cont hs.isCompact he).comp h).measurable) measurable_const measurable_const
  let key : ℂ → κ × P := fun q => (⟨r q,mem_range_self q⟩,pat q)
  have hkey : Measurable key := (hr.subtype_mk).prodMk hpat
  have hd0 : ∃ d : ℂ, d ∉ A := by
    by_contra! h
    exact Set.infinite_univ (hA.subset (fun x _ => h x))
  obtain ⟨d,hdA⟩ := hd0
  let rep : κ × P → ℂ := fun k =>
    if h : ∃ q : ℂ, ‖q‖ = 1 ∧ q ∉ A ∧ r q = k.1.val ∧ pat q = k.2
    then Classical.choose h else d
  have hrep (q : ℂ) (hu : ‖q‖ = 1) (hn : q ∉ A) :
      ‖rep (key q)‖ = 1 ∧ rep (key q) ∉ A ∧
        r (rep (key q)) = r q ∧ pat (rep (key q)) = pat q := by
    have h : ∃ v : ℂ, ‖v‖ = 1 ∧ v ∉ A ∧ r v = (key q).1.val ∧ pat v = (key q).2 :=
      ⟨q,hu,hn,rfl,rfl⟩
    dsimp only [rep]
    rw [dif_pos h]
    exact Classical.choose_spec h
  have hrepA (k : κ × P) : rep k ∉ A := by
    dsimp [rep]
    split_ifs with h
    · exact (Classical.choose_spec h).2.1
    · exact hdA
  let f : ℂ → ℂ := fun q => if q ∈ A then q else if ‖q‖ = 1 then rep (key q) else d
  have hf : Measurable f := by
    apply Measurable.ite hA.measurableSet measurable_id
    exact Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const)
      ((Measurable.of_discrete : Measurable rep).comp hkey) measurable_const
  have hfin : (range f).Finite := by
    apply ((hA.union (Set.finite_range rep)).insert d).subset
    rintro _ ⟨q,rfl⟩
    dsimp [f]
    split_ifs with h h'
    · exact mem_insert_of_mem _ (Or.inl h)
    · exact mem_insert_of_mem _ (Or.inr (mem_range_self _))
    · exact mem_insert _ _
  refine ⟨f,hf,hfin,?_,?_,?_⟩
  · intro q hq
    simp [f,hq]
  · intro q hq
    dsimp [f]
    rw [if_neg hq]
    split_ifs with h
    · exact hrepA _
    · exact hdA
  · intro q hq
    by_cases h : q ∈ A
    · simp only [f,if_pos h]
      exact ⟨hq,by simpa using hd,fun _ _ _ hp => hp⟩
    · have hq' := hrep q hq h
      have hclose : ‖q - rep (key q)‖ < δ := by
        calc
          _ = ‖(q-r q) + (r (rep (key q)) - rep (key q))‖ := by rw [hq'.2.2.1]; congr 1; abel
          _ ≤ ‖q-r q‖ + ‖r (rep (key q)) - rep (key q)‖ := norm_add_le _ _
          _ < δ := by
            rw [norm_sub_rev (r (rep (key q))) (rep (key q))]
            linarith [(hgrid q hq).2.1, (hgrid _ hq'.1).2.1]
      refine ⟨by simpa [f,h,hq] using hq'.1, by simpa [f,h,hq] using hclose, ?_⟩
      intro j p hp heq
      have ee := congrFun (congrFun hq'.2.2.2 j) (⟨p,hp⟩ : S)
      have pe : dot (T.source (rep (key q)) j) p = support S (T.source (rep (key q)) j) := by
        simpa [pat,heq] using ee
      simpa [f,h,hq] using pe


/-- A protected representative has precisely its original fiber. -/
theorem protected_fiber {A : Set ℂ} {f : ℂ → ℂ} (hf : EqOn f id A)
    (hout : ∀ q ∉ A, f q ∉ A) {p : ℂ} (hp : p ∈ A) :
    f ⁻¹' {p} = {p} := by
  ext q
  constructor
  · intro hq
    have heq : f q = p := mem_singleton_iff.mp hq
    have hqa : q ∈ A := by
      by_contra h
      exact hout q h (heq ▸ hp)
    exact mem_singleton_iff.mpr ((hf hqa).symm.trans heq)
  · intro hq
    have h : q = p := mem_singleton_iff.mp hq
    exact mem_singleton_iff.mpr ((hf (h ▸ hp)).trans h)

theorem protected_atom_mass {A : Set ℂ} {f : ℂ → ℂ}
    (hf : Measurable f) (hfix : EqOn f id A) (hout : ∀ q ∉ A, f q ∉ A)
    (μ : Measure ℂ) {p : ℂ} (hp : p ∈ A) :
    (μ.map f) {p} = μ {p} := by
  rw [Measure.map_apply hf (measurableSet_singleton p), protected_fiber hfix hout hp]

/-- On a protected atom, even the source-specific allocation is unchanged. -/
theorem protected_atom_integral {A : Set ℂ} {f : ℂ → ℂ}
    (hfix : EqOn f id A) (hout : ∀ q ∉ A, f q ∉ A)
    (μ : Measure ℂ) {p : ℂ} (hp : p ∈ A) (g : ℂ → ℂ) :
    (∫ q in f ⁻¹' {p}, g q ∂μ) = ∫ q in {p}, g q ∂μ := by
  rw [protected_fiber hfix hout hp]


/-- Averaging a source allocation in the fiber of a protected atom
recovers its original coefficient, provided the atom has positive mass. -/
theorem protected_atom_average {A : Set ℂ} {f : ℂ → ℂ}
    (hfix : EqOn f id A) (hout : ∀ q ∉ A, f q ∉ A)
    (μ : Measure ℂ) {p : ℂ} (hp : p ∈ A) (hm : μ.real {p} ≠ 0)
    (g : ℂ → ℝ) : cellAverage μ f p g = g p := by
  unfold cellAverage
  rw [protected_fiber hfix hout hp, integral_singleton]
  simp only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm, one_mul]

end Forest
end Bellman.General


