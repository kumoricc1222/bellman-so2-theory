import Bellman.Triangle.ContactLength

open Set MeasureTheory Bellman.SO2
noncomputable section
namespace Bellman.General

/-- Minimize time on the compact set of all maximizers. The event that
the first hit has occurred by a given time compares two support functions. -/
theorem first_contact (P : ℝ → ℂ) (hc : Continuous P) {L : ℝ} (hL : 0 ≤ L) :
    ∃ τ : ℂ → ℝ, Measurable τ ∧ ∀ n, τ n ∈ Icc 0 L ∧
      dot n (P (τ n)) = support (P '' Icc 0 L) n ∧
      ∀ t ∈ Icc 0 L, dot n (P t) = support (P '' Icc 0 L) n → τ n ≤ t := by
  let K := P '' Icc 0 L
  have k : IsCompact K := isCompact_Icc.image hc
  have e : K.Nonempty := (nonempty_Icc.mpr hL).image P
  let S (n : ℂ) := Icc 0 L ∩ {t | dot n (P t) = support K n}
  have ex (n : ℂ) : ∃ t, IsLeast (S n) t := by
    have c : IsCompact (S n) := isCompact_Icc.inter_right
      (isClosed_eq ((continuous_dot n).comp hc) continuous_const)
    obtain ⟨_,⟨t,ht,rfl⟩,he⟩ := support_attained k e n
    exact c.exists_isLeast ⟨t,ht,he⟩
  choose τ hτ using ex
  refine ⟨τ,measurable_of_Iic ?_,fun n => ⟨(hτ n).1.1,(hτ n).1.2,
    fun t ht he => (hτ n).2 (show t ∈ S n from ⟨ht,he⟩)⟩⟩
  intro a
  by_cases h : 0 ≤ a
  · let J := Icc 0 (min a L)
    have j : IsCompact (P '' J) := isCompact_Icc.image hc
    have ej : (P '' J).Nonempty := (nonempty_Icc.mpr (le_min h hL)).image P
    have eq : τ ⁻¹' Iic a = {n | support (P '' J) n = support K n} := by
      ext n
      change τ n ≤ a ↔ _
      constructor
      · intro hn
        have ht := (hτ n).1
        have hj : τ n ∈ J := ⟨ht.1.1,le_min hn ht.1.2⟩
        exact le_antisymm (support_mono ej k
          (image_mono (Icc_subset_Icc_right (min_le_right a L))) n)
          (ht.2.ge.trans (dot_le_support j (mem_image_of_mem P hj) n))
      · intro hn
        obtain ⟨_,⟨t,ht,rfl⟩,hd⟩ := support_attained j ej n
        exact ((hτ n).2 (show t ∈ S n from
          ⟨⟨ht.1,ht.2.trans (min_le_right _ _)⟩,hd.trans hn⟩)).trans
          (ht.2.trans (min_le_left _ _))
    rw [eq]
    exact (isClosed_eq (support_cont j ej) (support_cont k e)).measurableSet
  · have eq : τ ⁻¹' Iic a = ∅ :=
      Set.eq_empty_of_forall_not_mem fun n hn => h ((hτ n).1.1.1.trans hn)
    rw [eq]
    exact MeasurableSet.empty

/-- Replacing a strict time tail by a closed one can only matter at
countably many atoms of the time marginal. -/
theorem tail_endpoints {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    [IsFiniteMeasure π] (τ : Ω → ℝ) (hτ : Measurable τ) (v : Ω → ℂ) :
    {s : ℝ | (∫ ω, (if s < τ ω then v ω else 0) ∂π) ≠
      ∫ ω, (if s ≤ τ ω then v ω else 0) ∂π}.Countable := by
  let A (s : ℝ) := τ ⁻¹' {s}
  have c := Measure.countable_meas_pos_of_disjoint_iUnion (μ := π)
    (show ∀ s, MeasurableSet (A s) from fun s => hτ (measurableSet_singleton s))
    (show Pairwise (Function.onFun Disjoint A) from fun _ _ h =>
      disjoint_left.mpr fun _ hx hy => h ((mem_singleton_iff.mp hx).symm.trans
        (mem_singleton_iff.mp hy)))
  apply c.mono
  intro s hs
  by_contra h
  have hz : π (A s) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h)
  apply hs
  apply integral_congr_ae
  filter_upwards [ae_iff.mpr (show π {ω | ¬ τ ω ≠ s} = 0 by simpa [A] using hz)] with ω hw
  simp only [lt_iff_le_and_ne, Ne.symm hw, ne_eq, not_false_eq_true, and_true]

/-- Extend an interval path by its endpoints, with the same Lipschitz bound. -/
theorem extend_interval {L : ℝ} (hL : 0 ≤ L) (p : Icc 0 L → ℂ) (hp : LipschitzWith 1 p) :
    ∃ P : ℝ → ℂ, LipschitzWith 1 P ∧ (∀ t : Icc 0 L, P t = p t) ∧
      P '' Icc 0 L = range p := by
  let P := p ∘ Set.projIcc 0 L hL
  have eq (t : Icc 0 L) : P t = p t := by simp [P]
  refine ⟨P,by simpa using hp.comp (LipschitzWith.projIcc hL),eq,?_⟩
  exact Set.Subset.antisymm (by rintro _ ⟨t,_,rfl⟩; exact ⟨_,rfl⟩)
    (by rintro _ ⟨t,rfl⟩; exact ⟨t,t.property,eq t⟩)

end Bellman.General
