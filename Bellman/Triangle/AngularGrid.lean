import Bellman.Certification.Finite
import Bellman.Triangle.ProtectedFinite
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open Set MeasureTheory Bellman.SO2 Bellman.Certification
open scoped ComplexConjugate
noncomputable section
namespace Bellman.General

/-- Two weak comparisons at each cut distinguish both open sides and
the singleton cut itself. We use the principal chart (-π,π]. -/
def sameWindow (E : Set ℝ) (t u : ℝ) : Prop :=
  ∀ c ∈ E, (t ≤ c ↔ u ≤ c) ∧ (c ≤ t ↔ c ≤ u)

theorem sameWindow.symm {E : Set ℝ} {t u : ℝ} (h : sameWindow E t u) :
    sameWindow E u t := fun c hc => ⟨(h c hc).1.symm,(h c hc).2.symm⟩

theorem sameWindow.between {E : Set ℝ} {t u z : ℝ} (h : sameWindow E t u)
    (hz : z ∈ uIcc t u) : sameWindow E t z := by
  intro c hc
  obtain ⟨a,b⟩ := h c hc
  rcases mem_uIcc.mp hz with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨fun l => h₂.trans (a.mp l),h₁.trans⟩,⟨fun l => l.trans h₁,fun l => b.mpr (l.trans h₂)⟩⟩
  · exact ⟨⟨fun l => h₂.trans l,fun l => a.mpr (h₁.trans l)⟩,⟨fun l => (b.mp l).trans h₁,fun l => l.trans h₂⟩⟩

theorem sameWindow.cut {E : Set ℝ} {t u : ℝ} (h : sameWindow E t u)
    (ht : t ∈ E) : t = u :=
  le_antisymm ((h t ht).2.mp le_rfl) ((h t ht).1.mp le_rfl)

theorem window_width {δ : ℝ} (hd : 0 < δ) (D : Set ℝ) (hD : D.Finite) :
    ∃ E : Set ℝ, E.Finite ∧ D ⊆ E ∧
      ∀ t ∈ Ioc (-Real.pi) Real.pi, ∀ u, sameWindow E t u → |t-u| < δ := by
  let U (x : ℝ) := Ioo (x-δ/2) (x+δ/2)
  have O : ∀ x ∈ Icc (-Real.pi) Real.pi, U x ∈ nhds x :=
    fun _ _ => isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩
  obtain ⟨F,_,cov⟩ := isCompact_Icc.elim_nhds_subcover U O
  let E := D ∪ (fun x => x-δ/2) '' (↑F : Set ℝ) ∪ (fun x => x+δ/2) '' (↑F : Set ℝ)
  refine ⟨E,(hD.union (F.finite_toSet.image _)).union (F.finite_toSet.image _),
    fun _ h => Or.inl (Or.inl h),?_⟩
  intro t ht u hu
  obtain ⟨x,hx,hl,hr⟩ := mem_iUnion₂.mp (cov ⟨ht.1.le,ht.2⟩)
  have a := (hu (x-δ/2) (Or.inl (Or.inr ⟨x,hx,rfl⟩))).2.mp hl.le
  have b := (hu (x+δ/2) (Or.inr ⟨x,hx,rfl⟩)).1.mp hr.le
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

private theorem arg_cis_chart {t : ℝ} (ht : t ∈ Ioc (-Real.pi) Real.pi) :
    (cis t).arg = t := by
  rw [cis,Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ht

/-- A sign change of a pairwise score difference would put an event
between two angles of one window. -/
theorem window_preserves {S : Set ℂ} (hs : S.Finite) (he : S.Nonempty)
    {w q r : ℂ} (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    {E : Set ℝ} (ev : Complex.arg '' events S w ⊆ E) (eq : sameWindow E q.arg r.arg)
    {x : ℂ} (hx : x ∈ S) (hp : dot (q*w) x = support S (q*w)) :
    dot (r*w) x = support S (r*w) := by
  apply le_antisymm (dot_le_support hs.isCompact hx _)
  apply support_le he
  intro y hy
  by_contra! bad
  let d := conj w * (x-y)
  have id (z : ℂ) : dot z d = dot (z*w) x - dot (z*w) y := by
    unfold d
    rw [dot_comm,← dot_mul_right,mul_comm w,dot_comm,dot_sub]
  have neg : dot r d < 0 := by rw [id]; exact sub_neg.mpr bad
  have nz : d ≠ 0 := by intro a; rw [a,dot_zero] at neg; exact lt_irrefl _ neg
  let F := fun t => dot (cis t) d
  have a : 0 ≤ F q.arg := by
    unfold F
    rw [angle_of_unit hq,id,hp]
    exact sub_nonneg.mpr (dot_le_support hs.isCompact hy _)
  have b : F r.arg < 0 := by simpa [F,angle_of_unit hr] using neg
  have c : Continuous F := by simp only [F,dot_cis]; fun_prop
  obtain ⟨t,ht,ht'⟩ := intermediate_value_uIcc (a := q.arg) (b := r.arg)
    c.continuousOn (mem_uIcc_of_ge b.le a)
  have chart : t ∈ Ioc (-Real.pi) Real.pi := by
    rcases mem_uIcc.mp ht with ⟨i,j⟩|⟨i,j⟩
    · exact ⟨q.arg_mem_Ioc.1.trans_le i,j.trans r.arg_mem_Ioc.2⟩
    · exact ⟨r.arg_mem_Ioc.1.trans_le i,j.trans q.arg_mem_Ioc.2⟩
  have e : t ∈ E := ev ⟨cis t,mem_iUnion₂.mpr ⟨x,hx,mem_iUnion₂.mpr
    ⟨y,hy,transverse (norm_cis t) nz ht'⟩⟩,arg_cis_chart chart⟩
  have tr := (eq.symm.between (show t ∈ uIcc r.arg q.arg by rw [uIcc_comm]; exact ht)).symm.cut e
  exact b.ne (tr ▸ ht')

namespace Forest

def AngularMesh (T : Forest) (S : Set ℂ) (f : ℂ → ℂ) (δ : ℝ) : Prop :=
  (∃ E : Set ℝ, E.Finite ∧ Complex.arg '' T.schedule S ⊆ E ∧
    ∀ q r : ℂ, ‖q‖ = 1 → ‖r‖ = 1 → (f q = f r ↔ sameWindow E q.arg r.arg)) ∧
  (∀ q r : ℂ, ‖q‖ = 1 → ‖r‖ = 1 → f q = f r → |q.arg-r.arg| < δ) ∧
  (∀ q, ‖q‖ = 1 → ‖f q‖ = 1 ∧ f (f q) = f q ∧ ‖q-f q‖ < δ ∧
    T.preserves S q (f q) ∧ T.preserves S (f q) q)

theorem AngularMesh.connected {T : Forest} {S : Set ℂ} {f : ℂ → ℂ} {δ : ℝ}
    (h : T.AngularMesh S f δ) (p : ℂ) :
    OrdConnected {t : ℝ | t ∈ Ioc (-Real.pi) Real.pi ∧ f (cis t) = p} := by
  obtain ⟨E,_,_,key⟩ := h.1
  constructor
  rintro t ⟨ht,et⟩ u ⟨hu,eu⟩ z ⟨l,r⟩
  have hz : z ∈ Ioc (-Real.pi) Real.pi := ⟨ht.1.trans_le l,r.trans hu.2⟩
  have k := (key _ _ (norm_cis t) (norm_cis u)).mp (et.trans eu.symm)
  rw [arg_cis_chart ht,arg_cis_chart hu] at k
  refine ⟨hz,Eq.trans ((key _ _ (norm_cis z) (norm_cis t)).mpr ?_) et⟩
  rw [arg_cis_chart hz,arg_cis_chart ht]
  exact (k.between (mem_uIcc_of_le l r)).symm

end Forest
end Bellman.General
