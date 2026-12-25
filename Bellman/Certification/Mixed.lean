import Bellman.Certification.Phases

open Set Bellman.SO2 Bellman.General
open scoped Classical
noncomputable section
namespace Bellman.Certification

abbrev Coeff := ℝ × ℝ × ℝ

def HasForms (f : ℝ → ℝ) : Prop :=
  ∃ κ : Finset Coeff, ∀ t, ∃ x ∈ κ, f t = sinusoid x.1 x.2.1 x.2.2 t

def pointForm (n p : ℂ) (c : ℝ) : Coeff := (c, dot n p, dot (Complex.I*n) p)

theorem point_form (n p : ℂ) (c t : ℝ) :
    c + dot (cis t*n) p = sinusoid (pointForm n p c).1
      (pointForm n p c).2.1 (pointForm n p c).2.2 t := by
  simp only [pointForm,sinusoid,dot,Complex.mul_re,Complex.mul_im,cis_re,cis_im,
    Complex.I_re,Complex.I_im]
  ring

/-- A compact arc has two endpoint alternatives and two possible
stationary values. Including the lower radial value is harmless: later
event tests evaluate the actual support, never a spurious minimum. -/
theorem arc_forms (o v n : ℂ) {l r : ℝ} (h : l ≤ r) :
    HasForms (fun t => support (arcAt o v '' Icc l r) (cis t*n)) := by
  let d := ‖n‖ * ‖v‖
  refine ⟨{pointForm n (arcAt o v l) 0, pointForm n (arcAt o v r) 0,
    pointForm n o d, pointForm n o (-d)}, ?_⟩
  intro t
  let q := cis t*n
  obtain ⟨s,_,he,hs⟩ := arc_support o v q h
  dsimp only
  rw [← he]
  rcases hs with hsl|hsr|⟨_,hs⟩
  · exact ⟨pointForm n (arcAt o v s) 0,by simp [hsl],by simpa using point_form n (arcAt o v s) 0 t⟩
  · exact ⟨pointForm n (arcAt o v s) 0,by simp [hsr],by simpa using point_form n (arcAt o v s) 0 t⟩
  have hd : dot q v ^ 2 + dot q (v*Complex.I) ^ 2 = d ^ 2 := by
    have eq : dot q v ^ 2 + dot q (v*Complex.I) ^ 2 = dot q q * dot v v := by
      simp only [dot,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
      ring
    rw [eq,dot_self,dot_self]
    simp only [q,norm_mul,norm_cis,one_mul,d,mul_pow]
  rw [arc_projection]
  have sq := (stationary_value hs).trans hd
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
  · refine ⟨pointForm n o d,by simp,?_⟩
    rw [← point_form, sinusoid, add_assoc, e, add_comm]
  · refine ⟨pointForm n o (-d),by simp,?_⟩
    rw [← point_form, sinusoid, add_assoc, e, add_comm]

theorem HasForms.add {f g : ℝ → ℝ} (hf : HasForms f) (hg : HasForms g) :
    HasForms (fun t => f t + g t) := by
  obtain ⟨xs,hx⟩ := hf
  obtain ⟨ys,hy⟩ := hg
  refine ⟨(xs ×ˢ ys).image (fun z => z.1 + z.2),fun t => ?_⟩
  obtain ⟨x,hx,ex⟩ := hx t
  obtain ⟨y,hy,ey⟩ := hy t
  refine ⟨x+y,Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩,?_⟩
  simp only [ex,ey,sinusoid,Prod.fst_add,Prod.snd_add]
  ring

theorem union_forms {ι : Type*} [Fintype ι] (K : ι → Set ℂ) (n : ℂ)
    (hk : ∀ i, IsCompact (K i)) (hne : (⋃ i, K i).Nonempty)
    (hf : ∀ i, HasForms (fun t => support (K i) (cis t*n))) :
    HasForms (fun t => support (⋃ i, K i) (cis t*n)) := by
  unfold HasForms at hf
  choose κ hκ using hf
  have c := isCompact_iUnion hk
  refine ⟨Finset.univ.biUnion κ,fun t => ?_⟩
  obtain ⟨p,hp,he⟩ := support_attained c hne (cis t*n)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  have eq := le_antisymm (he.ge.trans (dot_le_support (hk i) hi _))
    (support_mono ⟨p,hi⟩ c (subset_iUnion K i) _)
  obtain ⟨x,hx,h⟩ := hκ i t
  exact ⟨x,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩,eq.trans h⟩

/-- Linear pieces contribute only their endpoints. Each arc is allowed
an arbitrary closed parameter interval, including singleton intervals. -/
theorem mixed_forms (T : Forest) {ι : Type*} [Fintype ι] (K : ι → Set ℂ)
    (hk : ∀ i, IsCompact (K i)) (hne : (⋃ i, K i).Nonempty)
    (pieces : ∀ i, (∃ p q : ℂ, K i = segment ℝ p q) ∨
      ∃ (o v : ℂ) (l r : ℝ), l ≤ r ∧ K i = arcAt o v '' Icc l r) :
    HasForms (fun t => T.phi (⋃ i, K i) (cis t)) := by
  have aux (n : ℂ) : HasForms (fun t => support (⋃ i, K i) (cis t*n)) := by
    apply union_forms K n hk hne
    intro i
    rcases pieces i with ⟨p,q,h⟩|⟨o,v,l,r,hl,h⟩
    · rw [h,← convexHull_pair]
      have hc : IsCompact ({p,q} : Set ℂ) := ((Set.finite_singleton q).insert p).isCompact
      have he : ({p,q} : Set ℂ).Nonempty := ⟨p,by simp⟩
      refine ⟨{pointForm n p 0,pointForm n q 0},fun t => ?_⟩
      dsimp only
      rw [support_convexHull_eq hc he]
      obtain ⟨z,hz,hz'⟩ := support_attained hc he (cis t*n)
      refine ⟨pointForm n z 0,?_,hz'.symm.trans (by simpa using point_form n z 0 t)⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl <;> simp
    · rw [h]
      exact arc_forms o v n hl
  exact ((aux T.u).add (aux T.v)).add (aux T.w)

end Bellman.Certification
