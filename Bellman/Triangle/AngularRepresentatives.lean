import Bellman.Triangle.AngularGrid
import Mathlib.Data.Real.Cardinality
import Bellman.Triangle.AtomTail

open Set MeasureTheory Bellman.SO2 Bellman.Certification
noncomputable section
namespace Bellman.General.Forest

/-- The selected representatives avoid the protected set. All positive
atoms may be split off first, leaving finite image on the remainder. -/
theorem window_representatives {E : Set ℝ} (hE : E.Finite) {A : Set ℂ}
    (hA : A.Countable) :
    ∃ f : ℂ → ℂ, Measurable f ∧ (f '' Aᶜ).Finite ∧ EqOn f id A ∧
      (∀ q ∉ A, f q ∉ A) ∧
      (∀ q, ‖q‖ = 1 → ‖f q‖ = 1 ∧ sameWindow E q.arg (f q).arg) ∧
      (∀ q r : ℂ, ‖q‖ = 1 → ‖r‖ = 1 → q ∉ A → r ∉ A →
        sameWindow E q.arg r.arg → f q = f r) := by
  classical
  letI : Fintype E := hE.fintype
  let K := E → Bool × Bool
  letI : DiscreteMeasurableSpace K := inferInstance
  let key : ℂ → K := fun q c => (decide (q.arg ≤ c.val),decide (c.val ≤ q.arg))
  have hk : Measurable key := by
    apply measurable_pi_lambda
    intro c
    have m {p : ℂ → Prop} [DecidablePred p] (h : MeasurableSet {x | p x}) :
        Measurable (fun x => decide (p x)) := by
      simpa only [Bool.decide_eq_true,decide_eq_true_eq] using
        (Measurable.ite h (measurable_const (a := true)) (measurable_const (a := false)))
    exact (m (measurableSet_le Complex.measurable_arg measurable_const)).prodMk
      (m (measurableSet_le measurable_const Complex.measurable_arg))
  have ke (q r : ℂ) : key q = key r ↔ sameWindow E q.arg r.arg := by
    constructor
    · intro h c hc
      simpa [key] using congrFun h (⟨c,hc⟩ : E)
    · intro h
      funext c
      simp [key,(h c c.property).1,(h c c.property).2]
  obtain ⟨d,hd⟩ : ∃ d : ℂ, d ∉ A := by
    by_contra! h
    have sub : (univ : Set ℝ) ⊆ Complex.re '' A := fun q _ => ⟨q,h _,Complex.ofReal_re q⟩
    exact Set.not_countable_univ ((hA.image Complex.re).mono sub)
  let rep (k : K) := if h : ∃ q : ℂ, ‖q‖ = 1 ∧ q ∉ A ∧ key q = k
    then Classical.choose h else d
  have hr (q : ℂ) (hq : ‖q‖ = 1) (a : q ∉ A) :
      ‖rep (key q)‖ = 1 ∧ rep (key q) ∉ A ∧ key (rep (key q)) = key q := by
    have h : ∃ x : ℂ, ‖x‖ = 1 ∧ x ∉ A ∧ key x = key q := ⟨q,hq,a,rfl⟩
    unfold rep
    rw [dif_pos h]
    exact Classical.choose_spec h
  let f := fun q : ℂ => if q ∈ A then q else if ‖q‖ = 1 then rep (key q) else d
  refine ⟨f,Measurable.ite hA.measurableSet measurable_id
    (Measurable.ite (measurableSet_eq_fun measurable_norm measurable_const)
      ((Measurable.of_discrete : Measurable rep).comp hk) measurable_const),?_,?_,?_,?_,?_⟩
  · apply ((Set.finite_range rep).insert d).subset
    rintro _ ⟨q,hq,rfl⟩
    unfold f
    rw [if_neg (show q ∉ A from hq)]
    split_ifs
    · exact mem_insert_of_mem _ (mem_range_self _)
    · exact mem_insert _ _
  · intro q hq
    simp [f,hq]
  · intro q hq
    by_cases h : ‖q‖ = 1
    · simpa [f,h,hq] using (hr q h hq).2.1
    · simpa [f,h,hq] using hd
  · intro q hq
    by_cases a : q ∈ A
    · simpa only [f,if_pos a] using And.intro hq ((ke q q).mp rfl)
    · simpa [f,a,hq] using And.intro (hr q hq a).1 ((ke _ _).mp (hr q hq a).2.2.symm)
  · intro q r hq hr aq ar k
    simp only [f,if_neg aq,if_neg ar,if_pos hq,if_pos hr,(ke q r).mpr k]

variable (T : Forest)

theorem window_contacts {S : Set ℂ} (hs : S.Finite) (he : S.Nonempty)
    {E : Set ℝ} (ev : Complex.arg '' T.schedule S ⊆ E)
    {q r : ℂ} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (k : sameWindow E q.arg r.arg) :
    T.preserves S q r := by
  intro j x hx hp
  fin_cases j
  · exact window_preserves hs he hq hr (w := T.u)
      ((image_mono (fun _ h => Or.inl (Or.inl h))).trans ev) k hx hp
  · exact window_preserves hs he hq hr (w := T.v)
      ((image_mono (fun _ h => Or.inl (Or.inr h))).trans ev) k hx hp
  · exact window_preserves hs he hq hr (w := T.w)
      ((image_mono (fun _ h => Or.inr h)).trans ev) k hx hp

theorem angular_grid {S A : Set ℂ} (hs : S.Finite) (he : S.Nonempty)
    (hA : A.Finite) {δ : ℝ} (hd : 0 < δ) :
    ∃ f : ℂ → ℂ, Measurable f ∧ (range f).Finite ∧ EqOn f id A ∧
      (∀ q ∉ A, f q ∉ A) ∧ T.AngularMesh S f δ := by
  obtain ⟨E,hE,sub,width⟩ := window_width hd _
    (((T.finite_schedule hs).union hA).image Complex.arg)
  have ev : Complex.arg '' T.schedule S ⊆ E := (image_mono subset_union_left).trans sub
  obtain ⟨f,hf,fin,fix,out,unit,keys⟩ := window_representatives hE hA.countable
  have mem (q r : ℂ) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
      (k : sameWindow E q.arg r.arg) (a : q ∈ A) : q = r := by
    have e := k.cut (sub ⟨q,Or.inr a,rfl⟩)
    exact (angle_of_unit hq).symm.trans ((congrArg cis e).trans (angle_of_unit hr))
  have iff (q r : ℂ) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) :
      f q = f r ↔ sameWindow E q.arg r.arg := by
    constructor
    · intro eq c hc
      have a := (unit q hq).2 c hc
      rw [eq] at a
      have b := (unit r hr).2 c hc
      exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
    · intro k
      by_cases a : q ∈ A
      · rw [mem q r hq hr k a]
      by_cases b : r ∈ A
      · rw [mem r q hr hq k.symm b]
      exact keys q r hq hr a b k
  refine ⟨f,hf,(hA.union fin).subset ?_,fix,out,⟨E,hE,ev,iff⟩,
    fun q r hq hr k => width _ q.arg_mem_Ioc _ ((iff _ _ hq hr).mp k),?_⟩
  · rintro _ ⟨q,rfl⟩
    by_cases h : q ∈ A
    · exact Or.inl (by rw [fix h]; exact h)
    · exact Or.inr ⟨q,h,rfl⟩
  · intro q hq
    obtain ⟨hu,k⟩ := unit q hq
    refine ⟨hu,((iff _ _ hq hu).mpr k).symm,?_,T.window_contacts hs he ev hq hu k,
      T.window_contacts hs he ev hu hq k.symm⟩
    have h : ‖q - f q‖ ≤ |q.arg - (f q).arg| := by
      simpa [arcAt,dist_eq_norm,angle_of_unit hq,angle_of_unit hu] using
        dist_arcAt_le 0 1 (f q).arg q.arg
    exact h.trans_lt (width _ q.arg_mem_Ioc _ k)

end Bellman.General.Forest


