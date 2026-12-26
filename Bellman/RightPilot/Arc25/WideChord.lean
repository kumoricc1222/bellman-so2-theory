import Bellman.RightPilot.Arc25.Chords

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap

/-- A positive atom lying in the disk limits the length of its own jump.
This also bounds chords that cross the end of the first moving window. -/
theorem jump_budget {a b l r : ℝ} (hab : a^2+b^2 = 1)
    (ha : 17/20 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hl : 0 ≤ l)
    (hr : 0 ≤ r) (hr' : r ≤ 1/4)
    (hp : ‖u r - (l:ℂ)*vq a b‖ ≤ 1) :
    ‖(l:ℂ)*vq a b‖ + 8/5 * r ≤ 1 := by
  have hpos := mul_nonneg hl hb
  have hnorm : ‖(l:ℂ)*vq a b‖ = l*b := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl]
    congr 1
    apply (sq_eq_sq₀ (norm_nonneg _) hb).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [vq]
    nlinarith only [congrArg (fun x : ℝ => b^2*x) hab]
  rw [hnorm]
  rcases hpos.eq_or_lt with h | h
  · linarith only [h,hr']
  have hsq := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hp
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simp only [u, cis_re, cis_im, Real.cos_neg, Real.sin_neg, vq,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im] at hsq
  have he : l*b ≤ 2*(b*Real.cos r-a*Real.sin r) := by
    apply le_of_mul_le_mul_left _ h
    have eq := congrArg (fun x : ℝ => (l*b)^2*x) hab
    change (l*b)^2*(a^2+b^2) = (l*b)^2*1 at eq
    nlinarith only [eq,hsq,Real.sin_sq_add_cos_sq r]
  have hs : 24/25 * r ≤ Real.sin r := by
    rcases hr.eq_or_lt with e|e
    · rw [← e]; norm_num
    have hh := Real.sin_gt_sub_cube e (by linarith only [hr'] : r ≤ 1)
    have ht : r^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀ hr hr' _
    nlinarith only [hh, mul_le_mul_of_nonneg_left ht hr,hr]
  have hs' := mul_le_mul ha hs (by positivity) (by linarith only [ha])
  linarith only [hs', he, mul_le_mul_of_nonneg_left (Real.cos_le_one r) hb, hb',hr]

theorem first_to_post {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (h : z ≤ 1/4)
    (hs : 0 ≤ s z) (hr : r z ≤ 1/4) (hl : 0 ≤ lam z) (b : Bounds z)
    {v : ℂ} (hv : firstWindow z v) : ‖afterQ z - v‖ ≤ 1 := by
  obtain ⟨δ,hδ,hv⟩ := hv
  have hr0 : 0 ≤ r z := hs.trans (hδ.1.trans hδ.2)
  have ha : 17/20 ≤ legA z := by
    exact (Real.le_sqrt (by norm_num) (by linarith only [h])).2 (by linarith only [h])
  have hb : legB z ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h]⟩
  have ht : 0 ≤ t z := div_nonneg (legB_pos hz.1).le (legA_pos hz.2).le
  have ht' : t z ≤ 3/5 := (div_le_iff₀ (legA_pos hz.2)).2 (by linarith only [ha,hb])
  have hend (x : ℝ) (hx : x ∈ Icc (s z) (r z)) : ‖u x - u (r z)‖ ≤ r z :=
    (u_chord_le x (r z)).trans (by
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
      linarith only [hx.1,hs])
  have hw : ‖v - u (r z)‖ ≤ 8/5 * r z := by
    rcases hv with rfl|rfl
    · have eq : xProfile (t z) (r z) (s z) δ - u (r z) =
          u (s z) - u (r z) + (t z:ℂ)*Complex.I*(u δ-u (r z)) := by
        unfold xProfile
        ring
      rw [eq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
        Complex.norm_I,mul_one]
      have e := mul_le_mul ht' (hend δ hδ) (norm_nonneg _) (by norm_num)
      linarith only [e,hend (s z) ⟨le_rfl,hδ.1.trans hδ.2⟩]
    · linarith only [hend δ hδ,hr0]
  have hj := jump_budget (legs_sq hz.1.le hz.2.le) ha (legB_pos hz.1).le hb hl hr0 hr b.post
  rw [norm_sub_rev, afterQ]
  convert (norm_add_le (v-u (r z)) ((lam z:ℂ)*vq (legA z) (legB z))).trans
    (by linarith only [hj,hw] :
      ‖v-u (r z)‖ + ‖(lam z:ℂ)*vq (legA z) (legB z)‖ ≤ 1) using 2
  abel

end Bellman.RightPilot.Arc25.Gap
