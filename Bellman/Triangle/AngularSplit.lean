import Bellman.Triangle.Coherent
import Bellman.Triangle.Adaptive

open Set Bellman.SO2
noncomputable section
namespace Bellman.General

/-- Order the entire closed contact windows by strict representatives.
Weak contacts at a shared face may agree, but cannot reverse. -/
theorem weak_window_order {S K : Set ℂ} (hs : S.Finite)
    (he : ∀ w ∈ S, w ∈ K.extremePoints ℝ)
    {cut : ℝ} (hc : ∀ x ∈ S, ¬ StrictSupportOn S (cis cut) x)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    {a b u v : ℝ} (ha : a ∈ Ioo cut (cut+2*Real.pi))
    (hb : b ∈ Ioo cut (cut+2*Real.pi))
    (hu : u ∈ Ioo cut (cut+2*Real.pi)) (hv : v ∈ Ioo cut (cut+2*Real.pi))
    (hax : StrictSupportOn S (cis a) x) (hby : StrictSupportOn S (cis b) y)
    (hab : a < b) (hux : SupportsOn S (cis u) x) (hvy : SupportsOn S (cis v) y) :
    u ≤ v := by
  by_contra! h
  let m := (v+u)/2
  have hm : v < m ∧ m < u := by unfold m; constructor <;> linarith
  have h1 : 0 < min (u-m) (cut+2*Real.pi-u) :=
    lt_min (sub_pos.mpr hm.2) (sub_pos.mpr hu.2)
  have h2 : 0 < min (m-v) (v-cut) := lt_min (sub_pos.mpr hm.1) (sub_pos.mpr hv.1)
  obtain ⟨s,hs',hsx⟩ := exists_strict_support_near hs he h1 hx hux
  obtain ⟨t,ht',hty⟩ := exists_strict_support_near hs he h2 hy hvy
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs'
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht'
  have sm : m < s := by linarith [(abs_lt.mp hs₁).1]
  have tm : t < m := by linarith [(abs_lt.mp ht₁).2]
  have sw : s ∈ Ioo cut (cut+2*Real.pi) :=
    ⟨hv.1.trans (hm.1.trans sm),by linarith [(abs_lt.mp hs₂).2]⟩
  have tw : t ∈ Ioo cut (cut+2*Real.pi) :=
    ⟨by linarith [(abs_lt.mp ht₂).1],tm.trans (hm.2.trans hu.2)⟩
  exact (strict_support_angle_order hx hy hne (hc x hx) (hc y hy)
    ha sw hb tw hax hsx hby hty hab).asymm (tm.trans sm)

/-- A split after a specified initial block of the normal order determines
one supporting edge in every compatible closed witness window. All weak
contacts of either side lie on the corresponding side of that edge. -/
theorem angular_split {A B K : Set ℂ} (ha : A.Finite) (hb : B.Finite)
    (dis : Disjoint A B) (he : ∀ w ∈ A ∪ B, w ∈ K.extremePoints ℝ)
    {cut : ℝ} (hc : ∀ x ∈ A ∪ B, ¬ StrictSupportOn (A ∪ B) (cis cut) x)
    (angle : ℂ → ℝ)
    (rep : ∀ x ∈ A ∪ B, angle x ∈ Ioo cut (cut+2*Real.pi) ∧
      StrictSupportOn (A ∪ B) (cis (angle x)) x)
    (ord : ∀ x ∈ A, ∀ y ∈ B, angle x < angle y)
    {x y : ℂ} (hx : x ∈ A) (hy : y ∈ B)
    {l r : ℝ} (hl : l ∈ Ioo cut (cut+2*Real.pi)) (hr : r ∈ Ioo cut (cut+2*Real.pi))
    (hlx : dot (cis l) x = support (A ∪ B) (cis l))
    (hry : dot (cis r) y = support (A ∪ B) (cis r)) :
    ∃ t ∈ Icc l r, ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧
      (∀ z ∈ A ∪ B, dot (cis t) z = support (A ∪ B) (cis t) ↔ z = a ∨ z = b) ∧
      (∀ z ∈ A, ∀ u ∈ Ioo cut (cut+2*Real.pi), SupportsOn (A ∪ B) (cis u) z → u ≤ t) ∧
      (∀ z ∈ B, ∀ u ∈ Ioo cut (cut+2*Real.pi), SupportsOn (A ∪ B) (cis u) z → t ≤ u) := by
  have c := (ha.union hb).isCompact
  have weak {z : ℂ} {u : ℝ} (h : dot (cis u) z = support (A ∪ B) (cis u)) :
      SupportsOn (A ∪ B) (cis u) z := fun _ hz => (dot_le_support c hz _).trans_eq h.symm
  have order (i : ℂ) (hi : i ∈ A) (j : ℂ) (hj : j ∈ B)
      {u v : ℝ} (hu : u ∈ Ioo cut (cut+2*Real.pi)) (hv : v ∈ Ioo cut (cut+2*Real.pi)) :=
    weak_window_order (ha.union hb) he hc (Or.inl hi) (Or.inr hj)
      (show i ≠ j from fun e => disjoint_left.mp dis hi (e.symm ▸ hj))
      (rep i (Or.inl hi)).1 (rep j (Or.inr hj)).1 hu hv
      (rep i (Or.inl hi)).2 (rep j (Or.inr hj)).2 (ord i hi j hj)
  obtain ⟨t,ht,a,hA,b,hB,hn,ea,eb⟩ := adaptive_face ha.isCompact hb.isCompact dis
    (order x hx y hy hl hr (weak hlx) (weak hry)) hx hy hlx hry
  have hw : t ∈ Ioo cut (cut+2*Real.pi) := ⟨hl.1.trans_le ht.1,ht.2.trans_lt hr.2⟩
  refine ⟨t,ht,a,hA,b,hB,hn,?_,fun z hz u hu h => order z hz b hB hu hw h (weak eb),
    fun z hz u hu h => order a hA z hz hw hu (weak ea) h⟩
  intro z hz
  constructor
  · intro ez
    exact extreme_face_eq_pair (show cis t ≠ 0 by intro e; simpa [e] using norm_cis t)
      (he a (.inl hA)) (he b (.inr hB)) (he z hz) hn (eb.trans ea.symm) (ez.trans ea.symm)
  · rintro (rfl|rfl)
    · exact ea
    · exact eb

end Bellman.General
