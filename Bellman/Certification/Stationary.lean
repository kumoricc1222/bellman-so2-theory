import Bellman.Certification.Phases

open Set
noncomputable section
namespace Bellman.Certification

/-- A translate of the integer π-lattice meets a bounded closed interval
in a finite set, including intervals spanning several periods. -/
theorem finite_pi_lattice (a l r : ℝ) :
    {t : ℝ | t ∈ Icc l r ∧ ∃ k : ℤ, (k : ℝ)*Real.pi = t-a}.Finite := by
  let f : ℤ → ℝ := fun k => a + (k : ℝ)*Real.pi
  let s := Icc ⌊(l-a)/Real.pi⌋ ⌈(r-a)/Real.pi⌉
  apply ((Set.finite_Icc _ _ : s.Finite).image f).subset
  rintro t ⟨⟨hl,hr⟩,k,hk⟩
  refine ⟨k,⟨?_,?_⟩,?_⟩
  · apply (Int.cast_le (R := ℝ)).mp
    apply (Int.floor_le _).trans
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith
  · apply (Int.cast_le (R := ℝ)).mp
    apply le_trans _ (Int.le_ceil _)
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith
  · dsimp [f]; linarith

/-- If the sinusoidal part is nonzero, any two stationary points differ
by an integral multiple of π. -/
theorem stationary_difference {A B x y : ℝ} (hn : A ≠ 0 ∨ B ≠ 0)
    (hx : stationary A B x) (hy : stationary A B y) :
    Real.sin (x-y) = 0 := by
  unfold stationary at hx hy
  rw [Real.sin_sub]
  rcases hn with ha|hb
  · have h : A * (Real.sin x * Real.cos y - Real.cos x * Real.sin y) = 0 := by
      linear_combination (Real.cos x) * hy - (Real.cos y) * hx
    exact (mul_eq_zero.mp h).resolve_left ha
  · have h : B * (Real.sin x * Real.cos y - Real.cos x * Real.sin y) = 0 := by
      linear_combination (Real.sin x) * hy - (Real.sin y) * hx
    exact (mul_eq_zero.mp h).resolve_left hb

theorem finite_stationary {A B l r : ℝ} (hn : A ≠ 0 ∨ B ≠ 0) :
    {t : ℝ | t ∈ Icc l r ∧ stationary A B t}.Finite := by
  classical
  by_cases he : {t : ℝ | t ∈ Icc l r ∧ stationary A B t}.Nonempty
  · obtain ⟨a,ha,hs⟩ := he
    apply (finite_pi_lattice a l r).subset
    rintro t ⟨ht,hst⟩
    refine ⟨ht,?_⟩
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp (stationary_difference hn hst hs)
    exact ⟨k,hk⟩
  · simpa only [Set.not_nonempty_iff_eq_empty.mp he] using (Set.finite_empty : (∅ : Set ℝ).Finite)

theorem stationary_constant (t : ℝ) : stationary 0 0 t := by simp [stationary]

theorem sinusoid_constant (c t : ℝ) : sinusoid c 0 0 t = c := by simp [sinusoid]

/-- A nonconstant sinusoid has finitely many roots at any level on a
bounded interval. Midpoint stationarity handles tangencies. -/
theorem finite_sinusoid_level {c A B v l r : ℝ} (hn : A ≠ 0 ∨ B ≠ 0) :
    {t : ℝ | t ∈ Icc l r ∧ sinusoid c A B t = v}.Finite := by
  classical
  by_cases he : {t : ℝ | t ∈ Icc l r ∧ sinusoid c A B t = v}.Nonempty
  · obtain ⟨a,ha,hav⟩ := he
    let L := {t : ℝ | t ∈ Icc l r ∧ ∃ k : ℤ, (k : ℝ)*Real.pi = t-a}
    let S := {t : ℝ | t ∈ Icc l r ∧ stationary A B t}
    have hf : (L ∪ (fun s : ℝ => 2*s-a) '' S).Finite :=
      (finite_pi_lattice a l r).union ((finite_stationary hn).image _)
    apply hf.subset
    rintro t ⟨ht,htv⟩
    have h : A*(Real.cos t-Real.cos a) + B*(Real.sin t-Real.sin a) = 0 := by
      unfold sinusoid at hav htv
      linarith
    rw [Real.cos_sub_cos, Real.sin_sub_sin] at h
    have h' : (-A*Real.sin ((t+a)/2) + B*Real.cos ((t+a)/2)) *
        Real.sin ((t-a)/2) = 0 := by
      have heq : 2 * ((-A*Real.sin ((t+a)/2) + B*Real.cos ((t+a)/2)) *
          Real.sin ((t-a)/2)) = 0 := by
        calc
          _ = A * (-2 * Real.sin ((t+a)/2) * Real.sin ((t-a)/2)) +
                B * (2 * Real.sin ((t-a)/2) * Real.cos ((t+a)/2)) := by ring
          _ = 0 := h
      linarith
    rcases mul_eq_zero.mp h' with hs|hs
    · right
      refine ⟨(t+a)/2,⟨?_,hs⟩,?_⟩
      · constructor <;> linarith [ht.1,ht.2,ha.1,ha.2]
      · dsimp; ring
    · left
      obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hs
      refine ⟨ht,2*k,?_⟩
      push_cast
      linarith
  · simpa only [Set.not_nonempty_iff_eq_empty.mp he] using
      (Set.finite_empty : (∅ : Set ℝ).Finite)

/-- Switching events between two distinct coefficient triples are finite.
Identical functions are allowed to tie on a whole window. -/
theorem finite_sinusoid_ties {c A B d D E l r : ℝ}
    (hn : (c,A,B) ≠ (d,D,E)) :
    {t : ℝ | t ∈ Icc l r ∧ sinusoid c A B t = sinusoid d D E t}.Finite := by
  classical
  by_cases h : A-D ≠ 0 ∨ B-E ≠ 0
  · apply (finite_sinusoid_level (c := c-d) (v := 0) (l := l) (r := r) h).subset
    rintro t ⟨ht,he⟩
    refine ⟨ht,?_⟩
    unfold sinusoid at *
    linarith
  · push_neg at h
    obtain ⟨ha,hb⟩ := h
    have ha' : A = D := sub_eq_zero.mp ha
    have hb' : B = E := sub_eq_zero.mp hb
    have hc : c ≠ d := by
      intro he
      apply hn
      simp [he,ha',hb']
    have he : {t : ℝ | t ∈ Icc l r ∧ sinusoid c A B t = sinusoid d D E t} = ∅ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_,ht⟩
      apply hc
      unfold sinusoid at ht
      rw [ha',hb'] at ht
      linarith
    rw [he]
    exact Set.finite_empty

/-- A finite set of candidates for the minimum on a closed phase window. -/
def phaseCandidates (A B l r : ℝ) : Set ℝ :=
  {l,r} ∪ {t | t ∈ Icc l r ∧ stationary A B t}

theorem finite_phaseCandidates {A B l r : ℝ} (hn : A ≠ 0 ∨ B ≠ 0) :
    (phaseCandidates A B l r).Finite :=
  (Set.toFinite _).union (finite_stationary hn)

theorem finite_phase_check {c A B l r m : ℝ} (h : l ≤ r) :
    (∀ t ∈ Icc l r, m ≤ sinusoid c A B t) ↔
      ∀ t ∈ phaseCandidates A B l r, m ≤ sinusoid c A B t := by
  constructor
  · intro a t ht
    rcases ht with ht|ht
    · rcases Set.mem_insert_iff.mp ht with e|e
      · simpa [e] using a l (left_mem_Icc.mpr h)
      · have e' : t = r := Set.mem_singleton_iff.mp e
        simpa [e'] using a r (right_mem_Icc.mpr h)
    · exact a _ ht.1
  · intro a
    apply (lower_phase h).mpr
    refine ⟨a l (Or.inl (by simp)),a r (Or.inl (by simp)),?_⟩
    intro t ht hs
    exact a t (Or.inr ⟨Ioo_subset_Icc_self ht,hs⟩)

theorem constant_phase_check {c l r m : ℝ} (h : l ≤ r) :
    (∀ t ∈ Icc l r, m ≤ sinusoid c 0 0 t) ↔ m ≤ c := by
  simp only [sinusoid_constant]
  exact ⟨fun a => a l (left_mem_Icc.mpr h),fun a _ _ => a⟩

/-- For finitely many phases, all nontrivial pairwise switches and
nonconstant stationary events in a bounded window form a finite set. -/
def phaseEvents {ι : Type*} (c A B : ι → ℝ) (l r : ℝ) : Set ℝ :=
  (⋃ i : ι, {t | t ∈ Icc l r ∧ (A i ≠ 0 ∨ B i ≠ 0) ∧ stationary (A i) (B i) t}) ∪
  (⋃ i : ι, ⋃ j : ι, {t | t ∈ Icc l r ∧
    (c i,A i,B i) ≠ (c j,A j,B j) ∧
    sinusoid (c i) (A i) (B i) t = sinusoid (c j) (A j) (B j) t})

theorem finite_phaseEvents {ι : Type*} [Finite ι] (c A B : ι → ℝ) (l r : ℝ) :
    (phaseEvents c A B l r).Finite := by
  classical
  unfold phaseEvents
  apply Set.Finite.union
  · apply Set.finite_iUnion
    intro i
    by_cases h : A i ≠ 0 ∨ B i ≠ 0
    · exact (finite_stationary (l := l) (r := r) h).subset
        (fun _ ht => ⟨ht.1,ht.2.2⟩)
    · have he : {t : ℝ | t ∈ Icc l r ∧ (A i ≠ 0 ∨ B i ≠ 0) ∧
          stationary (A i) (B i) t} = ∅ := by
        ext t
        simp [h]
      rw [he]
      exact Set.finite_empty
  · apply Set.finite_iUnion
    intro i
    apply Set.finite_iUnion
    intro j
    by_cases h : (c i,A i,B i) ≠ (c j,A j,B j)
    · exact (finite_sinusoid_ties (l := l) (r := r) h).subset
        (fun _ ht => ⟨ht.1,ht.2.2⟩)
    · have he : {t : ℝ | t ∈ Icc l r ∧ (c i,A i,B i) ≠ (c j,A j,B j) ∧
          sinusoid (c i) (A i) (B i) t = sinusoid (c j) (A j) (B j) t} = ∅ := by
        ext t
        simp [h]
      rw [he]
      exact Set.finite_empty

end Bellman.Certification




