import Bellman.Triangle.AngularGrid

open Set Bellman.SO2 Bellman.Certification
noncomputable section
namespace Bellman.General

private theorem interior_window {E : Set ℝ} {l r : ℝ}
    (gap : ∀ c ∈ E, c ≤ l ∨ r ≤ c) {x y : ℝ}
    (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) : sameWindow E x y := by
  intro c hc
  rcases gap c hc with h | h
  · simp [not_le.mpr (h.trans_lt hx.1),not_le.mpr (h.trans_lt hy.1),
      h.trans hx.1.le,h.trans hy.1.le]
  · simp [not_le.mpr (hx.2.trans_le h),not_le.mpr (hy.2.trans_le h),
      hx.2.le.trans h,hy.2.le.trans h]

theorem window_closed_support {S : Set ℂ} (hs : S.Finite) (he : S.Nonempty)
    {w : ℂ} {E : Set ℝ} (ev : Complex.arg '' events S w ⊆ E)
    {l r : ℝ} (hl : -Real.pi ≤ l) (hr : r ≤ Real.pi) (lt : l < r)
    (gap : ∀ c ∈ E, c ≤ l ∨ r ≤ c) :
    ∃ x ∈ S, ∀ t ∈ Icc l r, dot (cis t*w) x = support S (cis t*w) := by
  obtain ⟨a,ha⟩ := (Set.nonempty_Ioo.mpr lt)
  obtain ⟨x,hx,hp⟩ := support_attained hs.isCompact he (cis a*w)
  refine ⟨x,hx,?_⟩
  have chart (z : ℝ) (hz : z ∈ Ioo l r) : (cis z).arg = z := by
    rw [cis,Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I ⟨hl.trans_lt hz.1,hz.2.le.trans hr⟩
  have eq : EqOn (fun t => dot (cis t*w) x) (fun t => support S (cis t*w)) (Ioo l r) := by
    intro t ht
    apply window_preserves hs he (norm_cis a) (norm_cis t) ev _ hx hp
    rw [chart a ha,chart t ht]
    exact interior_window gap ha ht
  have c : Continuous (fun t => dot (cis t*w) x) := by
    have d : Continuous (fun q : ℂ => dot q x) := by unfold dot; fun_prop
    exact d.comp (continuous_cis.mul continuous_const)
  have d := eq.closure c ((support_cont hs.isCompact he).comp (continuous_cis.mul continuous_const))
  rw [closure_Ioo lt.ne] at d
  exact fun t ht => d ht

namespace Forest
/-- Finite subdivision for (3.10), with ties allowed at both endpoints. -/
theorem finite_windows (T : Forest) {S : Set ℂ} (hs : S.Finite) (he : S.Nonempty) :
    ∃ E : Set ℝ, E.Finite ∧ Complex.arg '' T.schedule S ⊆ E ∧
      ∀ t ∈ Icc (-Real.pi) Real.pi, ∃ l ∈ E, ∃ r ∈ E, t ∈ Icc l r ∧ r-l < Real.pi ∧
        ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∀ u ∈ Icc l r,
          T.witness x y z (cis u) = T.phi S (cis u) := by
  obtain ⟨D,hD,ev,small⟩ := window_width (half_pos Real.pi_pos)
    _ ((T.finite_schedule hs).image Complex.arg)
  let E := insert (-Real.pi) (insert Real.pi D)
  have hf : E.Finite := (hD.insert _).insert _
  have sub : D ⊆ E := fun _ h => Or.inr (Or.inr h)
  refine ⟨E,hf,ev.trans sub,?_⟩
  intro t ht
  obtain ⟨l,⟨le,lt⟩,maxl⟩ := (hf.inter_of_left (Iic t)).isCompact.exists_isGreatest
    ⟨-Real.pi,Or.inl rfl,ht.1⟩
  obtain ⟨r,⟨re,tr⟩,minr⟩ := (hf.inter_of_left (Ici t)).isCompact.exists_isLeast
    ⟨Real.pi,Or.inr (Or.inl rfl),ht.2⟩
  have hl : -Real.pi ≤ l := maxl ⟨Or.inl rfl,ht.1⟩
  have hr : r ≤ Real.pi := minr ⟨Or.inr (Or.inl rfl),ht.2⟩
  refine ⟨l,le,r,re,⟨lt,tr⟩,?_⟩
  change l ≤ t at lt
  change t ≤ r at tr
  rcases (lt.trans tr).eq_or_lt with h|h
  · subst r
    obtain ⟨x,hx,ex⟩ := support_attained hs.isCompact he (cis l*T.u)
    obtain ⟨y,hy,ey⟩ := support_attained hs.isCompact he (cis l*T.v)
    obtain ⟨z,hz,ez⟩ := support_attained hs.isCompact he (cis l*T.w)
    refine ⟨by simpa using Real.pi_pos,x,hx,y,hy,z,hz,?_⟩
    intro u hu
    obtain rfl := le_antisymm hu.1 hu.2
    simp only [witness,phi,ex,ey,ez]
  have gap (c : ℝ) (hc : c ∈ D) : c ≤ l ∨ r ≤ c :=
    (le_total c t).imp (fun a => maxl ⟨sub hc,a⟩) (fun a => minr ⟨sub hc,a⟩)
  have width := small ((3*l+r)/4) ⟨by linarith,by linarith⟩ ((l+3*r)/4)
    (interior_window gap ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩)
  have keep (w : ℂ) (hw : events S w ⊆ T.schedule S) :=
    window_closed_support hs he ((image_mono hw).trans ev) hl hr h gap
  obtain ⟨x,hx,ex⟩ := keep T.u (fun _ a => Or.inl (Or.inl a))
  obtain ⟨y,hy,ey⟩ := keep T.v (fun _ a => Or.inl (Or.inr a))
  obtain ⟨z,hz,ez⟩ := keep T.w (fun _ a => Or.inr a)
  refine ⟨by linarith [(abs_lt.mp width).1],x,hx,y,hy,z,hz,?_⟩
  intro u hu
  simp only [witness,phi,ex u hu,ey u hu,ez u hu]
end Forest
end Bellman.General
