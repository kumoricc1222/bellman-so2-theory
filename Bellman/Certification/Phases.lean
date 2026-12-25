import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Bellman.Certification.Angular
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Set Bellman.SO2
noncomputable section
namespace Bellman.Certification

def sinusoid (c A B t : ℝ) := c + A*Real.cos t + B*Real.sin t
def stationary (A B t : ℝ) := -A*Real.sin t + B*Real.cos t = 0

theorem derivative (c A B t : ℝ) : HasDerivAt (sinusoid c A B)
    (-A*Real.sin t + B*Real.cos t) t := by
  unfold sinusoid
  simpa only [mul_neg,neg_mul] using
    (((Real.hasDerivAt_cos t).const_mul A).const_add c).add
      ((Real.hasDerivAt_sin t).const_mul B)

theorem lower_phase {l r c A B m : ℝ} (h : l ≤ r) :
    (∀ t ∈ Icc l r, m ≤ sinusoid c A B t) ↔
      m ≤ sinusoid c A B l ∧ m ≤ sinusoid c A B r ∧
      ∀ t ∈ Ioo l r, stationary A B t → m ≤ sinusoid c A B t := by
  constructor
  · exact fun a => ⟨a l (left_mem_Icc.mpr h),a r (right_mem_Icc.mpr h),
      fun t ht _ => a t (Ioo_subset_Icc_self ht)⟩
  · rintro ⟨hl,hr,hs⟩ t ht
    obtain ⟨s,hmem,hs'⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr h)
      (show Continuous (sinusoid c A B) by unfold sinusoid; fun_prop).continuousOn
    refine le_trans ?_ (hs' ht)
    rcases hmem.1.eq_or_lt with e|el
    · rwa [← e]
    rcases hmem.2.eq_or_lt with e|er
    · rwa [e]
    exact hs s ⟨el,er⟩ ((hs'.isLocalMin (Icc_mem_nhds el er)).hasDerivAt_eq_zero
      (derivative c A B s))

theorem stationary_value {A B t : ℝ} (h : stationary A B t) :
    (A*Real.cos t+B*Real.sin t)^2 = A^2+B^2 := by
  unfold stationary at h
  have e : (A*Real.cos t+B*Real.sin t)^2 + (-A*Real.sin t+B*Real.cos t)^2 =
      (A^2+B^2)*(Real.sin t^2+Real.cos t^2) := by ring
  rw [h,Real.sin_sq_add_cos_sq] at e; simpa using e

theorem arc_projection (o v q : ℂ) (t : ℝ) :
    dot q (arcAt o v t) = sinusoid (dot q o) (dot q v) (dot q (v*Complex.I)) t := by
  simp only [arcAt,dot,sinusoid,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,cis_re,cis_im,Complex.I_re,Complex.I_im]
  ring

theorem arc_support (o v q : ℂ) {l r : ℝ} (h : l ≤ r) :
    ∃ t ∈ Icc l r, dot q (arcAt o v t) = support (arcAt o v '' Icc l r) q ∧
    (t = l ∨ t = r ∨ (t ∈ Ioo l r ∧ stationary (dot q v) (dot q (v*Complex.I)) t)) := by
  have cont : Continuous (arcAt o v) := continuous_const.add (continuous_const.mul continuous_cis)
  obtain ⟨x,hx,eq⟩ := support_attained (isCompact_Icc.image cont)
    ((Set.nonempty_Icc.mpr h).image _) q
  obtain ⟨t,ht,rfl⟩ := hx
  refine ⟨t,ht,eq,?_⟩
  rcases ht.1.eq_or_lt with e|el
  · exact Or.inl e.symm
  rcases ht.2.eq_or_lt with e|er
  · exact Or.inr (Or.inl e)
  have a : IsMaxOn (sinusoid (dot q o) (dot q v) (dot q (v*Complex.I))) (Icc l r) t := by
    intro s hs
    change sinusoid (dot q o) (dot q v) (dot q (v*Complex.I)) s ≤ sinusoid (dot q o) (dot q v) (dot q (v*Complex.I)) t
    rw [← arc_projection,← arc_projection,eq]
    exact dot_le_support (isCompact_Icc.image cont) (mem_image_of_mem _ hs) _
  exact Or.inr (Or.inr ⟨⟨el,er⟩,(a.isLocalMax (Icc_mem_nhds el er)).hasDerivAt_eq_zero
    (derivative _ _ _ _)⟩)

theorem arc_radial {l r t : ℝ} (o v q : ℂ) (ht : t ∈ Icc l r)
    (hq : ‖q‖ = 1) (align : v * cis t = ‖v‖ • q) :
    support (arcAt o v '' Icc l r) q = dot q o + ‖v‖ := by
  have h : Continuous (arcAt o v) := continuous_const.add (continuous_const.mul continuous_cis)
  apply le_antisymm
  · apply support_le (⟨_,mem_image_of_mem _ ht⟩)
    rintro _ ⟨s,_,rfl⟩
    rw [arcAt,dot_add]
    have b := dot_le q (v*cis s)
    rw [hq,one_mul,norm_mul,norm_cis,mul_one] at b
    exact add_le_add le_rfl b
  · have b := dot_le_support (isCompact_Icc.image h) (mem_image_of_mem _ ht) q
    simpa only [arcAt,align,dot_add,dot_smul,dot_self,hq,one_pow,mul_one] using b

theorem winner {ι : Type*} (K : ι → Set ℂ) (i : ι)
    (h : IsCompact (⋃ j, K j)) (c : ∀ j, IsCompact (K j)) (e : (K i).Nonempty)
    (n : ℂ) (b : ∀ j, support (K j) n ≤ support (K i) n) :
    support (⋃ j, K j) n = support (K i) n := by
  apply le_antisymm _ (support_mono e h (subset_iUnion K i) _)
  apply support_le (e.mono (subset_iUnion K i))
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact (dot_le_support (c j) hj _).trans (b j)

theorem phase_escape (T : Bellman.General.Forest) {S : Set ℂ} (h : IsCompact S) (e : S.Nonempty)
    (cover : ∀ t ∈ Icc (-Real.pi) Real.pi,
      ∃ l r c A B, t ∈ Icc l r ∧
      (∀ s ∈ Icc l r, T.phi S (cis s) = sinusoid c A B s) ∧
      T.R ≤ sinusoid c A B l ∧ T.R ≤ sinusoid c A B r ∧
      ∀ s ∈ Ioo l r, stationary A B s → T.R ≤ sinusoid c A B s) : T.escapes S := by
  rw [T.criterion h e,T.le_m h e]
  intro q hq
  obtain ⟨l,r,c,A,B,ht,eq,b⟩ := cover q.arg ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
  rw [← angle_of_unit hq,eq _ ht]
  exact (lower_phase (ht.1.trans ht.2)).mpr b _ ht

end Bellman.Certification
