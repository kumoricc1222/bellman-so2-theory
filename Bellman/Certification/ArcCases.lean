import Bellman.Certification.MixedEscape

open Set Bellman.SO2 Bellman.General
open scoped Classical
noncomputable section
namespace Bellman.Certification

/-- Exact sum of the two sine interpolation weights on a short window. -/
theorem weights_sum {l r : ℝ} (t : ℝ) (hl : l < r) (hr : r-l < Real.pi) :
    Real.sin (r-t)/Real.sin (r-l) + Real.sin (t-l)/Real.sin (r-l) =
    Real.cos (t-(l+r)/2) / Real.cos ((r-l)/2) := by
  let m := (l+r)/2
  have id (s : ℝ) : Real.cos m * Real.cos s + Real.sin m * Real.sin s =
      Real.cos (s-m) := by rw [Real.cos_sub]; ring
  have eq := interpolate (Real.cos m) (Real.sin m) l r t hl hr
  have pos : 0 < Real.cos ((r-l)/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩
  rw [id,id,id,show l-m = -((r-l)/2) by unfold m; ring,Real.cos_neg,
    show r-m = (r-l)/2 by unfold m; ring] at eq
  rw [eq_div_iff pos.ne',add_mul]
  exact eq.symm

/-- For a unit query, a non-radial maximum occurs at an endpoint.
The alternative stationary value is a global minimum and can never
strictly improve either endpoint, even on a wrapped interval. -/
theorem arc_endpoints (o v q : ℂ) {l r : ℝ} (h : l ≤ r) (hq : ‖q‖ = 1)
    (miss : ∀ t ∈ Icc l r, v * cis t ≠ ‖v‖ • q) :
    support (arcAt o v '' Icc l r) q =
      max (dot q (arcAt o v l)) (dot q (arcAt o v r)) := by
  have cont : Continuous (arcAt o v) := continuous_const.add (continuous_const.mul continuous_cis)
  have k : IsCompact (arcAt o v '' Icc l r) := isCompact_Icc.image cont
  apply le_antisymm _ (max_le (dot_le_support k (mem_image_of_mem _ (left_mem_Icc.mpr h)) q)
    (dot_le_support k (mem_image_of_mem _ (right_mem_Icc.mpr h)) q))
  obtain ⟨s,hs,e,alt⟩ := arc_support o v q h
  rw [← e]
  rcases alt with rfl|rfl|⟨_,stat⟩
  · exact le_max_left _ _
  · exact le_max_right _ _
  have sq : dot q (v*cis s) ^ 2 = ‖v‖ ^ 2 := by
    have proj := arc_projection o v q s
    rw [arcAt,dot_add,sinusoid,add_assoc,add_right_inj] at proj
    have id : dot q v ^ 2 + dot q (v*Complex.I) ^ 2 = dot q q * dot v v := by
      simp only [dot,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
      ring
    rw [proj,stationary_value stat,id,dot_self,dot_self,hq,one_pow,one_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with ep|en
  · exfalso
    apply miss s hs
    have eq : ‖v * cis s - ‖v‖ • q‖ ^ 2 = 0 := by
      rw [← dot_self,sub_dot,dot_sub,dot_sub,dot_smul,smul_dot,smul_dot,dot_smul,
        dot_comm (v*cis s) q,ep,dot_self,dot_self,norm_mul,norm_cis,hq]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp eq))
  · apply le_trans _ (le_max_left _ _)
    rw [arcAt,arcAt,dot_add,dot_add,en]
    have low := (abs_le.mp (abs_dot_le q (v*cis l))).1
    simp only [hq,norm_mul,norm_cis,one_mul,mul_one] at low
    exact add_le_add le_rfl low

theorem arc_support_cases (o v q : ℂ) {l r : ℝ} (h : l ≤ r) (hq : ‖q‖ = 1) :
    support (arcAt o v '' Icc l r) q =
      if ∃ t ∈ Icc l r, v * cis t = ‖v‖ • q then dot q o + ‖v‖
      else max (dot q (arcAt o v l)) (dot q (arcAt o v r)) := by
  split_ifs with a
  · obtain ⟨t,ht,ha⟩ := a
    exact arc_radial o v q ht hq ha
  · exact arc_endpoints o v q h hq (fun t ht e => a ⟨t,ht,e⟩)

end Bellman.Certification
