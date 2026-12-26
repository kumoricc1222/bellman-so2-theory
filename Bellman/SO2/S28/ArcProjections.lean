import Bellman.SO2.S28.Transfer
import Bellman.SO2.Harmonic
import Bellman.SO2.FiniteSources

/-! Projection estimates for the A tails in the two clean arc windows.
The estimates admit arbitrary nonnegative selections of chord forces. -/

namespace Bellman.SO2.S28

open Set

private theorem dot_cis_cis (u v : ℝ) : dot (cis u) (cis v) = Real.cos (u-v) := by
  simp only [dot,cis_re,cis_im,Real.cos_sub]

private theorem dot_tangent_cis (p u : ℝ) : dot (tangent p) (cis u) = Real.sin (u-p) := by
  simp only [dot,tangent_re,tangent_im,cis_re,cis_im,Real.sin_sub]
  ring

private theorem dot_sum_first {ι : Type*} [Fintype ι] (w : ℂ) (v : ι → ℂ) :
    dot (∑ i, v i) w = ∑ i, dot (v i) w := by
  simp only [dot_comm _ w, dot_sum_right]

/-- When the arc state is written from its initial end, every early X
direction points inward with a uniform negative projection. -/
theorem initial_X_projection {ι : Type*} [Fintype ι]
    {p q θ α : ℝ} (hα : α ∈ Icc p q)
    (hd : q-p ≤ θ) (hw : θ+(q-p) ≤ Real.pi/2) (hθ : 0 ≤ θ)
    (t m : ι → ℝ) (ht : ∀ i, t i ∈ Icc p q) (hm : ∀ i, 0 ≤ m i) :
    dot (tangent p-∑ i, m i • cis (t i)) (cis (α+θ-Real.pi/2)) ≤ -Real.cos (θ+(q-p)) := by
  have ha₀ : 0 ≤ α+θ-p := by linarith only [hα.1,hθ]
  have ha₁ : α+θ-p ≤ θ+(q-p) := by linarith only [hα.2]
  have hcos : Real.cos (θ+(q-p)) ≤ Real.cos (α+θ-p) :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha₀ (by linarith only [hw,Real.pi_pos]) ha₁
  have hbase : dot (tangent p) (cis (α+θ-Real.pi/2)) = -Real.cos (α+θ-p) := by
    rw [dot_tangent_cis, show α+θ-Real.pi/2-p = (α+θ-p)-Real.pi/2 by ring, Real.sin_sub_pi_div_two]
  have hsum : 0 ≤ dot (∑ i, m i • cis (t i)) (cis (α+θ-Real.pi/2)) := by
    rw [dot_sum_first]
    apply Finset.sum_nonneg
    intro i _
    rw [smul_dot,dot_cis_cis]
    apply mul_nonneg (hm i)
    apply Real.cos_nonneg_of_mem_Icc
    have hv := ht i
    exact ⟨by linarith only [hw,hα.2,hv.1,Real.pi_pos],by linarith only [hd,hα.1,hv.2]⟩
  rw [sub_dot,hbase]
  linarith only [hcos,hsum]

/-- The complementary representation from the final arc end controls the
early E direction, with the same bound for every visit order. -/
theorem final_E_projection {ι : Type*} [Fintype ι]
    {p q θ α : ℝ} (hα : α ∈ Icc p q)
    (hd : q-p ≤ θ) (hw : θ+(q-p) ≤ Real.pi/2)
    (t m : ι → ℝ) (ht : ∀ i, t i ∈ Icc p q) (hm : ∀ i, 0 ≤ m i) :
    dot (tangent q+∑ i, m i • cis (t i)) (-cis (α+θ)) ≤ -Real.sin (θ-(q-p)) := by
  have hsin : Real.sin (θ-(q-p)) ≤ Real.sin (α+θ-q) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hd,Real.pi_pos])
      (by linarith only [hw,hα.2,hα.1]) (by linarith only [hα.1])
  have hsum : 0 ≤ dot (∑ i, m i • cis (t i)) (cis (α+θ)) := by
    rw [dot_sum_first]
    apply Finset.sum_nonneg
    intro i _
    rw [smul_dot,dot_cis_cis]
    apply mul_nonneg (hm i)
    apply Real.cos_nonneg_of_mem_Icc
    have hv := ht i
    exact ⟨by linarith only [hw,hα.2,hv.1,Real.pi_pos],by linarith only [hd,hα.1,hv.2,Real.pi_pos]⟩
  rw [dot_neg,add_dot,dot_tangent_cis]
  linarith only [hsin,hsum]

/-- A late-E correction has a strictly inward direction relative to the
initial arc state. The estimate holds uniformly throughout the late window. -/
theorem late_E_projection {ι : Type*} [Fintype ι]
    {p q u U : ℝ} (hp : p ≤ 0) (hq : q ≤ 0)
    (hu : u ∈ Icc 0 U) (hwin : U-p ≤ Real.pi)
    (t m : ι → ℝ) (ht : ∀ i, t i ∈ Icc p q) (hm : ∀ i, 0 ≤ m i) :
    dot (tangent p-∑ i, m i • cis (t i)) (1-cis u) ≤
      -2*Real.sin (u/2)*Real.cos (U/2-p) := by
  have hs : 0 ≤ Real.sin (u/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hu.1])
      (by linarith only [hu.2,hwin,hp,Real.pi_pos])
  have hc : Real.cos (U/2-p) ≤ Real.cos (u/2-p) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [hu.1,hp])
      (by linarith only [hu.1,hu.2,hwin]) (by linarith only [hu.2])
  have hv : dot (tangent p) (1-cis u) =
      -2*Real.sin (u/2)*Real.cos (u/2-p) := by
    rw [dot_sub, ← cis_zero, dot_tangent_cis, dot_tangent_cis]
    rw [show (0:ℝ)-p = (u/2-p)-u/2 by ring, show u-p = (u/2-p)+u/2 by ring,
      Real.sin_sub, Real.sin_add]
    ring
  have hdot (i : ι) : 0 ≤ dot (cis (t i)) (1-cis u) := by
    have hti := ht i
    rw [dot_sub, ← cis_zero, dot_cis_cis, dot_cis_cis, sub_zero]
    rw [← Real.cos_neg (t i), ← Real.cos_neg (t i-u)]
    apply sub_nonneg.mpr (Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith only [hti.2,hq]) (by linarith only [hti.1,hu.2,hwin])
      (by linarith only [hu.1]))
  have hsum : 0 ≤ dot (∑ i, m i • cis (t i)) (1-cis u) := by
    rw [dot_sum_first]
    exact Finset.sum_nonneg fun i _ => by rw [smul_dot]; exact mul_nonneg (hm i) (hdot i)
  have hmul := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*Real.sin (u/2) by positivity)
  rw [sub_dot,hv]
  linarith only [hmul,hsum]

/-- Length of the normalized late-E correction at one angle. -/
theorem norm_late_E_correction {u : ℝ} (hu : u ∈ Icc 0 Real.pi) :
    ‖1-cis u‖ = 2*Real.sin (u/2) := by
  have hp : 0 ≤ Real.sin (u/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hu.1])
      (by linarith only [hu.2,Real.pi_pos])
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg two_pos.le hp)).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re,Complex.one_im,cis_re,cis_im]
  have hs : Real.cos u = 1-2*Real.sin (u/2)^2 := by
    conv_lhs => rw [show u = 2*(u/2) by ring,Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq (u/2)]
  have hh := Real.sin_sq_add_cos_sq u
  nlinarith only [hs,hh]

/-- Combined leg loads point inward by at least the minimum of the two
bounds. Independent contact choices and coincident vertices are allowed. -/
theorem endpoint_loads_projection {ι : Type*} [Fintype ι]
    {p q θ : ℝ} (hθ : 0 ≤ θ) (hd : q-p ≤ θ) (hw : θ+(q-p) ≤ Real.pi/2)
    (t l r mx my : ι → ℝ) (ht : ∀ i, t i ∈ Icc p q)
    (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ r i) (hx : ∀ i, 0 ≤ mx i) (hy : ∀ i, 0 ≤ my i)
    {v : ℂ} (hvl : v = tangent p-∑ i, l i • cis (t i))
    (hvr : v = tangent q+∑ i, r i • cis (t i)) :
    let E := ∑ i, (mx i • cis (t i+θ-Real.pi/2) + my i • (-cis (t i+θ)))
    let mass := ∑ i, (mx i + my i)
    let μ := min (Real.sin (θ-(q-p))) (Real.cos (θ+(q-p)))
    ‖E‖ ≤ mass ∧ dot v E ≤ -μ*mass := by
  dsimp only
  constructor
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,norm_neg,norm_cis,norm_cis,
      Real.norm_of_nonneg (hx i),Real.norm_of_nonneg (hy i),mul_one,mul_one]
  · rw [dot_sum_right,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hX := initial_X_projection (ht i) hd hw hθ t l ht hl
    have hY := final_E_projection (ht i) hd hw t r ht hr
    rw [← hvl] at hX
    rw [← hvr] at hY
    have hX' := mul_le_mul_of_nonneg_left
      (hX.trans (neg_le_neg (min_le_right (Real.sin (θ-(q-p))) (Real.cos (θ+(q-p)))))) (hx i)
    have hY' := mul_le_mul_of_nonneg_left
      (hY.trans (neg_le_neg (min_le_left (Real.sin (θ-(q-p))) (Real.cos (θ+(q-p)))))) (hy i)
    rw [dot_add,dot_smul,dot_smul]
    linarith only [hX',hY']

/-- Pre-F unit-disk estimate when the two old initial atoms are both
processed. The late mass and the remaining early mass share one budget. -/
theorem clean_pre_anchor_force_le {ι : Type*} [Fintype ι]
    {p q θ τ : ℝ} (hp : -θ ≤ p) (hpq : p ≤ q) (hq : q ≤ 0)
    (hθ : θ ∈ Ioo 0 (Real.pi/4)) (hτ : 0 ≤ τ) (hw : 0 ≤ q+θ)
    (t l r mx my late : ι → ℝ) (ht : ∀ i, t i ∈ Icc p q)
    (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ r i)
    (hx : ∀ i, 0 ≤ mx i) (hy : ∀ i, 0 ≤ my i)
    (hml : ∀ i, 0 ≤ late i) (hlsum : ∑ i, late i ≤ τ)
    {width : ℝ} (hmass : ∑ i, (mx i+my i) ≤ width-τ)
    (hsize : width ≤ 2*min (Real.sin (θ-(q-p))) (Real.cos (θ+(q-p))))
    (hdisk : τ*Real.sin ((q+θ)/2) ≤ Real.cos ((q+θ)/2-p))
    (hsine : 4*Real.sin ((q+θ)/2) ≤ 1)
    {v : ℂ} (hvl : v = tangent p-∑ i, l i • cis (t i))
    (hvr : v = tangent q+∑ i, r i • cis (t i)) (hv : ‖v‖ ≤ 1) :
    ‖v + (∑ i, late i • (1-cis (t i+θ))) +
      ∑ i, (mx i • cis (t i+θ-Real.pi/2) + my i • (-cis (t i+θ)))‖ ≤ 1 := by
  let E := ∑ i, (mx i • cis (t i+θ-Real.pi/2) + my i • (-cis (t i+θ)))
  let D := ∑ i, late i • (1-cis (t i+θ))
  let amp := ∑ i, late i * Real.sin ((t i+θ)/2)
  have hup (i : ι) : t i+θ ∈ Icc 0 (q+θ) := by
    have hi := ht i
    exact ⟨by linarith only [hp,hi.1], by linarith only [hi.2]⟩
  have hpi : q+θ-p ≤ Real.pi := by linarith only [hq,hθ.2,hp,Real.pi_pos]
  have hsin : 0 ≤ Real.sin ((q+θ)/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hw])
      (by linarith only [hq,hθ.2,Real.pi_pos])
  have hay : amp ≤ τ*Real.sin ((q+θ)/2) := by
    calc
      amp ≤ ∑ i, late i*Real.sin ((q+θ)/2) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hml i)
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith only [(hup i).1,Real.pi_pos])
          (by linarith only [hq,hθ.2,Real.pi_pos])
          (by linarith only [(hup i).2])
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hlsum hsin
  have hD : ‖D‖ ≤ 2*amp := by
    unfold D amp
    rw [Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_of_nonneg (hml i),
      norm_late_E_correction ⟨(hup i).1,by linarith only [(hup i).2,hq,hθ.2,Real.pi_pos]⟩]
    exact le_of_eq (by ring)
  have hproj : dot v D ≤ -2*Real.cos ((q+θ)/2-p)*amp := by
    unfold D amp
    rw [dot_sum_right, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [dot_smul]
    have h := late_E_projection (show p ≤ 0 from hpq.trans hq) hq (hup i) hpi t l ht hl
    rw [← hvl] at h
    have hm := mul_le_mul_of_nonneg_left h (hml i)
    linarith only [hm]
  obtain ⟨hE,hEp⟩ := endpoint_loads_projection hθ.1.le (by linarith only [hq,hp])
    (by linarith only [hq,hp,hθ.2]) t l r mx my ht hl hr hx hy hvl hvr
  exact transferred_initial_norm_le hv hD hproj hE hEp hτ hay hdisk hsine hsize hmass

/-- Post-M unit-disk estimate while the full terminal atom group remains. -/
theorem clean_post_anchor_force_le {ι : Type*} [Fintype ι]
    {p q θ : ℝ} (hθ : 0 ≤ θ) (hd : q-p ≤ θ) (hw : θ+(q-p) ≤ Real.pi/2)
    (t l r mx my : ι → ℝ) (ht : ∀ i, t i ∈ Icc p q)
    (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ r i)
    (hx : ∀ i, 0 ≤ mx i) (hy : ∀ i, 0 ≤ my i)
    (hsize : ∑ i, (mx i+my i) ≤ 2*min (Real.sin (θ-(q-p))) (Real.cos (θ+(q-p))))
    {v : ℂ} (hvl : v = tangent p-∑ i, l i • cis (t i))
    (hvr : v = tangent q+∑ i, r i • cis (t i)) (hv : ‖v‖ ≤ 1) :
    ‖v+∑ i, (mx i • cis (t i+θ-Real.pi/2) + my i • (-cis (t i+θ)))‖ ≤ 1 := by
  obtain ⟨hE,hEp⟩ := endpoint_loads_projection hθ hd hw t l r mx my ht hl hr hx hy hvl hvr
  exact inward_correction_norm_le hv hE hEp hsize

end Bellman.SO2.S28
