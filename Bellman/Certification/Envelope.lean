import Bellman.Certification.Stationary

open Set Filter Topology
noncomputable section
namespace Bellman.Certification

def phaseValue (x : ℝ × ℝ × ℝ) : ℝ → ℝ := sinusoid x.1 x.2.1 x.2.2

theorem continuous_phaseValue (x : ℝ × ℝ × ℝ) : Continuous (phaseValue x) := by
  unfold phaseValue sinusoid
  fun_prop

/-- Away from ties, a continuous selection from finitely many phases
agrees locally with its uniquely selected phase. -/
theorem eventually_phaseValue {κ : Finset (ℝ × ℝ × ℝ)} {f : ℝ → ℝ} {l r s : ℝ}
    (hf : ContinuousOn f (Icc l r))
    (cover : ∀ t ∈ Icc l r, ∃ x ∈ κ, f t = phaseValue x t)
    (hs : s ∈ Ioo l r) {x : ℝ × ℝ × ℝ} (_hx : x ∈ κ)
    (he : f s = phaseValue x s)
    (unique : ∀ y ∈ κ, phaseValue y s = phaseValue x s → y = x) :
    ∀ᶠ t in 𝓝 s, f t = phaseValue x t := by
  classical
  have hf' : ContinuousAt f s := (hf s (Ioo_subset_Icc_self hs)).continuousAt
    (Icc_mem_nhds hs.1 hs.2)
  have hsep : ∀ᶠ t in 𝓝 s, ∀ y ∈ κ, y ≠ x → f t ≠ phaseValue y t := by
    apply (eventually_all_finite κ.finite_toSet).2
    intro y hy
    by_cases h : y = x
    · exact Eventually.of_forall (fun _ hn => (hn h).elim)
    · have hn : f s - phaseValue y s ≠ 0 := sub_ne_zero.mpr (by
        intro e
        exact h (unique y hy (e.symm.trans he)))
      have hv := (hf'.sub (continuous_phaseValue y).continuousAt).eventually_ne hn
      filter_upwards [hv] with t ht _
      exact sub_ne_zero.mp ht
  filter_upwards [hsep, Icc_mem_nhds hs.1 hs.2] with t ht ht'
  obtain ⟨y,hy,heq⟩ := cover t ht'
  have e : y = x := by
    by_contra h
    exact ht y hy h heq
  simpa [e] using heq

/-- Endpoints, nonconstant stationary points and distinct phase ties. -/
def envelopeEvents (κ : Finset (ℝ × ℝ × ℝ)) (l r : ℝ) : Set ℝ :=
  {l,r} ∪ {t | t ∈ Icc l r ∧ ∃ x ∈ κ,
    (x.2.1 ≠ 0 ∨ x.2.2 ≠ 0) ∧ stationary x.2.1 x.2.2 t} ∪
  {t | t ∈ Icc l r ∧ ∃ x ∈ κ, ∃ y ∈ κ, x ≠ y ∧ phaseValue x t = phaseValue y t}

theorem finite_envelopeEvents (κ : Finset (ℝ × ℝ × ℝ)) (l r : ℝ) :
    (envelopeEvents κ l r).Finite := by
  classical
  have h : (phaseEvents (fun x : {x // x ∈ κ} => x.val.1)
      (fun x => x.val.2.1) (fun x => x.val.2.2) l r).Finite := finite_phaseEvents _ _ _ _ _
  apply ((Set.toFinite ({l,r} : Set ℝ)).union h).subset
  intro t ht
  rcases ht with (ht|ht)|ht
  · exact Or.inl ht
  · obtain ⟨ht,x,hx,hn,hs⟩ := ht
    exact Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨x,hx⟩,ht,hn,hs⟩))
  · obtain ⟨ht,x,hx,y,hy,hxy,he⟩ := ht
    refine Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨x,hx⟩,mem_iUnion.mpr ⟨⟨y,hy⟩,ht,?_,he⟩⟩))
    intro eq
    apply hxy
    exact Prod.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq)

/-- A continuous finite selection attains its minimum at an endpoint,
a nontrivial tie or a nonconstant stationary point. Constant pieces
are handled by choosing the leftmost global minimizer. -/
theorem envelope_min_event {κ : Finset (ℝ × ℝ × ℝ)} {f : ℝ → ℝ} {l r : ℝ}
    (hlr : l ≤ r) (hf : ContinuousOn f (Icc l r))
    (cover : ∀ t ∈ Icc l r, ∃ x ∈ κ, f t = phaseValue x t) :
    ∃ s ∈ Icc l r, s ∈ envelopeEvents κ l r ∧ IsMinOn f (Icc l r) s := by
  classical
  obtain ⟨a,ha,ha'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlr) hf
  let S := Icc l r ∩ f ⁻¹' {f a}
  have hcl : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hc : IsCompact S := isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  have hne : S.Nonempty := ⟨a,ha,by simp⟩
  obtain ⟨s,hs,hleast⟩ := hc.exists_isLeast hne
  have hsi : s ∈ Icc l r := hs.1
  have hsa : f s = f a := hs.2
  have hmin : IsMinOn f (Icc l r) s := by
    intro t ht
    rw [hsa]
    exact ha' ht
  refine ⟨s,hsi,?_,hmin⟩
  rcases hsi.1.eq_or_lt with e|el
  · exact Or.inl (Or.inl (by simp [← e]))
  rcases hsi.2.eq_or_lt with e|er
  · exact Or.inl (Or.inl (by simp [e]))
  obtain ⟨x,hx,hxs⟩ := cover s hsi
  by_cases ht : ∃ y ∈ κ, y ≠ x ∧ phaseValue y s = phaseValue x s
  · obtain ⟨y,hy,hyx,he⟩ := ht
    exact Or.inr ⟨hsi,y,hy,x,hx,hyx,he⟩
  have hu : ∀ y ∈ κ, phaseValue y s = phaseValue x s → y = x := by
    intro y hy he
    by_contra h
    exact ht ⟨y,hy,h,he⟩
  have hl := eventually_phaseValue hf cover ⟨el,er⟩ hx hxs hu
  by_cases hn : x.2.1 ≠ 0 ∨ x.2.2 ≠ 0
  · have hm : IsLocalMin (phaseValue x) s := by
      filter_upwards [hl, Icc_mem_nhds el er] with t he ht
      rw [← he, ← hxs]
      exact hmin ht
    have he := hm.hasDerivAt_eq_zero (derivative x.1 x.2.1 x.2.2 s)
    exact Or.inl (Or.inr ⟨hsi,x,hx,hn,he⟩)
  · push_neg at hn
    have heq (t : ℝ) : phaseValue x t = phaseValue x s := by
      simp [phaseValue, sinusoid, hn.1, hn.2]
    have ev : ∀ᶠ t in 𝓝[<] s, t ∈ Icc l r ∧ f t = f s ∧ t < s := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hl,
        mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds el er), self_mem_nhdsWithin] with t he ht ht'
      exact ⟨ht,he.trans ((heq t).trans hxs.symm),ht'⟩
    obtain ⟨t,hti,hte,hts⟩ := ev.exists
    have hts' : s ≤ t := hleast ⟨hti, by simpa only [mem_preimage,mem_singleton_iff, ← hsa] using hte⟩
    exact (not_lt_of_ge hts' hts).elim

theorem envelope_min_check {κ : Finset (ℝ × ℝ × ℝ)} {f : ℝ → ℝ} {l r m : ℝ}
    (hlr : l ≤ r) (hf : ContinuousOn f (Icc l r))
    (cover : ∀ t ∈ Icc l r, ∃ x ∈ κ, f t = phaseValue x t) :
    (∀ t ∈ Icc l r, m ≤ f t) ↔
      ∀ t ∈ Icc l r, t ∈ envelopeEvents κ l r → m ≤ f t := by
  constructor
  · exact fun h t ht _ => h t ht
  · intro h
    obtain ⟨s,hs,he,hm⟩ := envelope_min_event hlr hf cover
    exact fun t ht => (h s hs he).trans (hm ht)

end Bellman.Certification

