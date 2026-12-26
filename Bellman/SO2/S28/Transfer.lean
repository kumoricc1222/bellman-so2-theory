import Bellman.SO2.ArcForce

/-!
# The transferred tail force between the two anchor visits

In the (N, JN) frame the middle unit tangent is tangent (-q).
The mass still to be visited can be distributed arbitrarily among
the directions cis u. The full transfer bound makes the resulting
tail a convex combination of vectors in the unit disk.
-/

open Set

namespace Bellman.SO2.S28

private theorem middle_translation_norm_le {q τ : ℝ} (hτ : 0 ≤ τ) (hτq : τ ≤ -Real.sin q) :
    ‖tangent (-q) + (τ : ℂ)‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero,
    tangent_re, tangent_im, Real.sin_neg, Real.cos_neg, neg_neg, one_pow]
  nlinarith only [Real.sin_sq_add_cos_sq q, mul_nonpos_of_nonneg_of_nonpos hτ
    (show Real.sin q+τ ≤ 0 by linarith only [hτq]), mul_nonpos_of_nonneg_of_nonpos hτ
    (show Real.sin q ≤ 0 by linarith only [hτq,hτ])]

private theorem middle_phase_norm_le {q τ u : ℝ} (hτ : 0 ≤ τ)
    (hτq : τ ≤ -Real.sin q) (hq : 0 ≤ Real.cos q) (hu : u ∈ Icc 0 Real.pi) :
    ‖tangent (-q) + τ • (1-cis u)‖ ≤ 1 := by
  have hpos : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2
  have hneg : (Real.sin q+τ)*(1-Real.cos u)-Real.cos q*Real.sin u ≤ 0 := by
    apply sub_nonpos_of_le
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hτq])
      (sub_nonneg.2 (Real.cos_le_one u))).trans (mul_nonneg hq hpos)
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  have hsquare : ‖tangent (-q) + τ • (1-cis u)‖ ^ 2 =
      1 + 2*τ*((Real.sin q+τ)*(1-Real.cos u)-Real.cos q*Real.sin u) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, cis_re, cis_im,
      tangent_re, tangent_im, Real.sin_neg, Real.cos_neg, neg_neg]
    linear_combination Real.sin_sq_add_cos_sq q + τ^2*Real.sin_sq_add_cos_sq u
  rw [hsquare, one_pow]
  have hh := mul_nonpos_of_nonneg_of_nonpos hτ hneg
  linarith only [hh]

/-- One bound for all selections of the late initial E contacts in the middle window. -/
theorem transferred_middle_norm_le {ι : Type*} [Fintype ι] {q τ : ℝ} (u mass : ι → ℝ)
    (hτ : 0 ≤ τ) (hτq : τ ≤ -Real.sin q) (hq : 0 ≤ Real.cos q)
    (hu : ∀ i, u i ∈ Icc 0 Real.pi) (hm : ∀ i, 0 ≤ mass i)
    (hsum : ∑ i, mass i ≤ τ) :
    ‖tangent (-q) + (τ : ℂ) - ∑ i, mass i • cis (u i)‖ ≤ 1 := by
  classical
  rcases eq_or_lt_of_le hτ with hzero | hpos
  · have hz : τ = 0 := hzero.symm
    have hmass (i : ι) : mass i = 0 := by
      have hi := Finset.single_le_sum (f := mass) (fun j _ => hm j) (Finset.mem_univ i)
      exact (hi.trans (hsum.trans_eq hz)).antisymm (hm i)
    simp [hz, hmass]
  let weight (i : ι) := mass i / τ
  let sumWeight := ∑ i, weight i
  let W := tangent (-q) + (τ : ℂ)
  let V (i : ι) := tangent (-q) + τ • (1-cis (u i))
  have hw (i : ι) : 0 ≤ weight i := div_nonneg (hm i) hτ
  have hsw : sumWeight ≤ 1 := by
    change (∑ i, mass i / τ) ≤ 1
    rw [show (∑ i, mass i / τ) = (∑ i, mass i) / τ by
      simp only [div_eq_mul_inv, Finset.sum_mul]]
    exact (div_le_one hpos).2 hsum
  have hdecomp (i : ι) : V i = W - τ • cis (u i) := by
    unfold V W
    rw [smul_sub, Complex.real_smul, mul_one]
    abel
  have he :
      tangent (-q) + (τ : ℂ) - ∑ i, mass i • cis (u i) =
        (1-sumWeight) • W + ∑ i, weight i • V i := by
    have hterm (i : ι) : weight i • V i = weight i • W - mass i • cis (u i) := by
      rw [hdecomp, smul_sub, smul_smul, show weight i * τ = mass i from div_mul_cancel₀ _ hpos.ne']
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
    change W - _ = W - sumWeight • W + (sumWeight • W - _)
    abel
  rw [he]
  have hV (i : ι) : ‖V i‖ ≤ 1 := middle_phase_norm_le hτ hτq hq (hu i)
  have hW : ‖W‖ ≤ 1 := middle_translation_norm_le hτ hτq
  calc
    _ ≤ ‖(1-sumWeight) • W‖ + ‖∑ i, weight i • V i‖ := norm_add_le _ _
    _ ≤ (1-sumWeight) + ∑ i, weight i := by
      apply add_le_add
      · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hsw)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hW (sub_nonneg.2 hsw)
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_of_nonneg (hw i)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hV i) (hw i)
    _ = 1 := by change (1-sumWeight)+sumWeight = 1; ring

/-- A correction with bounded size and sufficiently negative scalar
projection keeps a vector in the closed unit disk. -/
theorem inward_correction_norm_le {v d : ℂ} {mass slope : ℝ}
    (hv : ‖v‖ ≤ 1) (hd : ‖d‖ ≤ mass)
    (hproj : dot v d ≤ -slope*mass) (hbudget : mass ≤ 2*slope) :
    ‖v+d‖ ≤ 1 := by
  have hm := (norm_nonneg d).trans hd
  have hs := (sq_le_sq₀ (norm_nonneg d) hm).2 hd
  have ht := (sq_le_sq₀ (norm_nonneg v) zero_le_one).2 hv
  have hmul := mul_nonneg hm (sub_nonneg.2 hbudget)
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_add_sq_dot]
  nlinarith only [hs,ht,hmul,hproj]

/-- The pre-F tail stays in the unit disk once the first two arc projection
estimates and the shared budget for early and late E mass are supplied. -/
theorem transferred_initial_norm_le {v d e : ℂ} {late amp halfSine χ μ width rest : ℝ}
    (hv : ‖v‖ ≤ 1) (hd : ‖d‖ ≤ 2*amp) (hdproj : dot v d ≤ -2*χ*amp)
    (he : ‖e‖ ≤ rest) (heproj : dot v e ≤ -μ*rest)
    (hlate : 0 ≤ late) (hamp : amp ≤ late*halfSine) (hχ : late*halfSine ≤ χ)
    (hsine : 4*halfSine ≤ 1) (hwidth : width ≤ 2*μ) (hrest : rest ≤ width-late) :
    ‖v+d+e‖ ≤ 1 := by
  have hinit : ‖v+d‖ ≤ 1 := inward_correction_norm_le (slope := χ) hv hd
    (by linarith only [hdproj]) (by linarith only [hamp,hχ])
  have hr := (norm_nonneg e).trans he
  have hx : dot d e ≤ (2*late*halfSine)*rest := by
    apply (dot_le _ _).trans
    apply (mul_le_mul_of_nonneg_left he (norm_nonneg d)).trans
    exact mul_le_mul_of_nonneg_right (hd.trans (by linarith only [hamp])) hr
  have hsum : dot (v+d) e ≤ -(μ-2*late*halfSine)*rest := by
    rw [add_dot]
    linarith only [hx,heproj]
  have hmass := mul_le_mul_of_nonneg_left hsine hlate
  exact inward_correction_norm_le hinit he hsum (by linarith only [hmass,hwidth,hrest])

end Bellman.SO2.S28
