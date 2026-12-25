import Bellman.Triangle.AngularSplit
import Bellman.Triangle.ClosedMarks

open Set Bellman.SO2 Bellman.Certification
noncomputable section
namespace Bellman.General

/-- At a specified cut in increasing strict-normal order the supporting
edge has exactly the last and first vertices of its two adjacent blocks.
Witness normals can be weak and may coincide. -/
theorem adjacent_face {A B K : Set ℂ} (ha : A.Finite) (hb : B.Finite)
    (dis : Disjoint A B) (he : ∀ w ∈ A ∪ B, w ∈ K.extremePoints ℝ)
    {cut : ℝ} (hc : ∀ x ∈ A ∪ B, ¬ StrictSupportOn (A ∪ B) (cis cut) x)
    (ang : ℂ → ℝ)
    (rep : ∀ x ∈ A ∪ B, ang x ∈ Ioo cut (cut+2*Real.pi) ∧
      StrictSupportOn (A ∪ B) (cis (ang x)) x)
    (ord : ∀ x ∈ A, ∀ y ∈ B, ang x < ang y)
    {p q : ℂ} (hp : p ∈ A) (hq : q ∈ B)
    (last : ∀ a ∈ A, a ≠ p → ang a < ang p)
    (first : ∀ b ∈ B, b ≠ q → ang q < ang b)
    {x y : ℂ} (hx : x ∈ A) (hy : y ∈ B)
    {l r : ℝ} (hl : l ∈ Ioo cut (cut+2*Real.pi)) (hr : r ∈ Ioo cut (cut+2*Real.pi))
    (hlx : dot (cis l) x = support (A ∪ B) (cis l))
    (hry : dot (cis r) y = support (A ∪ B) (cis r)) :
    ∃ t ∈ Icc l r, ∀ z ∈ A ∪ B, dot (cis t) z = support (A ∪ B) (cis t) ↔
      z = p ∨ z = q := by
  obtain ⟨t,ht,a,hA,b,hB,ne,edge,left,right⟩ :=
    angular_split ha hb dis he hc ang rep ord hx hy hl hr hlx hry
  have tw : t ∈ Ioo cut (cut+2*Real.pi) := ⟨hl.1.trans_le ht.1,ht.2.trans_lt hr.2⟩
  have weak {z : ℂ} (hz : z ∈ A ∪ B) (h : z = a ∨ z = b) :
      SupportsOn (A ∪ B) (cis t) z := fun u hu =>
    (dot_le_support (ha.union hb).isCompact hu _).trans_eq ((edge _ hz).mpr h).symm
  have ea := weak (.inl hA) (.inl rfl)
  have eb := weak (.inr hB) (.inr rfl)
  have str (z : ℂ) (hz : z ∈ A ∪ B) : SupportsOn (A ∪ B) (cis (ang z)) z := by
    intro u hu
    by_cases h : u = z
    · rw [h]
    · exact ((rep z hz).2 _ hu h).le
  have ap : a = p := by
    apply Classical.byContradiction
    intro h
    have pa := rep p (.inl hp)
    have aa := rep a (.inl hA)
    have le := weak_window_order (ha.union hb) he hc (.inl hA) (.inl hp) h
      aa.1 pa.1 tw pa.1 aa.2 pa.2 (last _ hA h) ea (str p (.inl hp))
    have eq := le.antisymm (left p hp _ pa.1 (str p (.inl hp)))
    rw [eq] at ea
    exact not_le_of_gt (pa.2 a (.inl hA) h) (ea p (.inl hp))
  have bq : b = q := by
    apply Classical.byContradiction
    intro h
    have qa := rep q (.inr hq)
    have ba := rep b (.inr hB)
    have le := weak_window_order (ha.union hb) he hc (.inr hq) (.inr hB) (Ne.symm h)
      qa.1 ba.1 qa.1 tw qa.2 ba.2 (first _ hB h) (str q (.inr hq)) eb
    have eq := (right q hq _ qa.1 (str q (.inr hq))).antisymm le
    rw [eq] at eb
    exact not_le_of_gt (qa.2 b (.inr hB) h) (eb q (.inr hq))
  exact ⟨t,ht,by rwa [← ap,← bq]⟩

/-- Between adjacent face normals the common vertex is the unique
support if the two faces intersect only there. -/
theorem open_cone {S : Set ℂ} {x : ℂ} {l r t : ℝ}
    (hl : SupportsOn S (cis l) x) (hr : SupportsOn S (cis r) x)
    (only : ∀ y ∈ S, dot (cis l) y = dot (cis l) x →
      dot (cis r) y = dot (cis r) x → y = x)
    (ht : t ∈ Ioo l r) (hw : r-l < Real.pi) : StrictSupportOn S (cis t) x := by
  intro y hy ne
  have id (u : ℝ) : dot (cis u) x - dot (cis u) y =
      (x-y).re * Real.cos u + (x-y).im * Real.sin u := by simp [dot,cis_re,cis_im]; ring
  have h := ht.1.trans ht.2
  have hd := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) hw
  have a := div_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht.2)
    (by linarith [ht.1])) hd
  have b := div_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht.1)
    (by linarith [ht.2])) hd
  apply sub_pos.mp
  rw [id,interpolate _ _ l r t h hw,← id l,← id r]
  rcases (hl y hy).eq_or_lt with e|e
  · have lt := lt_of_le_of_ne (hr y hy) (fun z => ne (only _ hy e z))
    exact add_pos_of_nonneg_of_pos (mul_nonneg a.le (sub_nonneg.mpr e.le)) (mul_pos b (sub_pos.mpr lt))
  · exact add_pos_of_pos_of_nonneg (mul_pos a (sub_pos.mpr e))
      (mul_nonneg b.le (sub_nonneg.mpr (hr y hy)))

end Bellman.General
