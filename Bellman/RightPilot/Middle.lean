import Bellman.RightPilot.MiddleReal
import Bellman.RightPilot.Tight
import Bellman.RightPilot.SmallUnit
import Bellman.RightPilot.Fifteen
import Bellman.RightPilot.Loose

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot

private theorem init255 {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (hu : z < 3/4) :
    let y := yRoot z
    let l := lam1 z y + lam2 z y
    ((1-z)*l-2*eta z y)^2 + (legA z*legB z*l+2*legB z*nu z y)^2 = 1 := by
  let y := yRoot z
  let l := lam1 z y + lam2 z y
  have h : aePrefixForce z 0 1 (small z 0) 255 =
      ⟨(1-z)*l-2*eta z y, legA z*legB z*l+2*legB z*nu z y⟩ := by
    rw [prefix_columns hz]
    apply Complex.ext <;>
      simp [Fin.sum_univ_succ, columns, pick3, pick2, Nat.testBit, small,
        Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul, l, y] <;> ring
  have hh := small_norm_255 hz hu
  rw [h,Complex.sq_norm,Complex.normSq_apply] at hh
  simpa only [pow_two] using hh

set_option maxHeartbeats 1800000 in
theorem middle_bounds {z σ : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) (hs : σ ∈ Icc (0:ℝ) (1/100)) :
    ∀ m ∈ ([63,127,15872,16128] : List ℕ), ‖aePrefixForce z σ 1 (small z σ) m‖ ≤ 1 := by
  have hu := b.trans zEvent_mem_slab.2
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have ha : legA z ∈ Icc (87/100:ℝ) (88/100) := by
    have u := zEvent_spec.1.2
    norm_num [zEventHi] at u
    exact ⟨(Real.le_sqrt (by norm_num) (by linarith : 0 ≤ 1-z)).2 (by linarith only [b,u]),
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [a]⟩⟩
  have hb : legB z ∈ Icc (48/100:ℝ) (50/100) :=
    ⟨(Real.le_sqrt (by norm_num) hz.1.le).2 (by linarith only [a]),
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hu]⟩⟩
  have hcos : Real.cos σ ∈ Icc (9999/10000:ℝ) 1 :=
    ⟨le_trans (by nlinarith only [hs.1,hs.2,mul_nonneg hs.1 (sub_nonneg.mpr hs.2)] :
      (9999/10000:ℝ) ≤ 1-σ^2/2) Real.one_sub_sq_div_two_le_cos, Real.cos_le_one _⟩
  have hsin : Real.sin σ ∈ Icc (0:ℝ) (1/100) :=
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2,Real.pi_gt_three]),
     (le_abs_self _).trans ((Real.abs_sin_le_abs.trans (abs_of_nonneg hs.1).le).trans hs.2)⟩
  obtain ⟨hl,ht,he⟩ := coarse_weights a b
  obtain ⟨_,he',hx⟩ := tight_weights a b
  have spl := sub_nonpos.mp (show eta z (yRoot z) - legA z * nu z (yRoot z) ≤ 0 from
    lam2_nonpos_below a b)
  obtain ⟨h₁,h₂,h₃⟩ := Middle.estimate ha hb (z := z) ⟨by linarith,by linarith⟩ hs
    hl ht he he' hcos hsin spl hx (init255 hz (by linarith))
  intro m hm
  rw [prefix_columns hz]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · convert h₁ using 2
    apply Complex.ext <;>
      simp [Fin.sum_univ_succ, columns, pick3, pick2, Nat.testBit, small,
        Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring
  · convert h₁ using 2
    apply Complex.ext <;>
      simp [Fin.sum_univ_succ, columns, pick3, pick2, Nat.testBit, small,
        Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring
  · rw [← norm_neg]
    convert h₂ using 2
    apply Complex.ext <;>
      simp [Fin.sum_univ_succ, columns, pick3, pick2, Nat.testBit, small,
        Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring
  · rw [← norm_neg]
    convert h₃ using 2
    apply Complex.ext <;>
      simp [Fin.sum_univ_succ, columns, pick3, pick2, Nat.testBit, small,
        Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

def critical : List ℕ := [31,255,1536,1792,3584,3840,7680,7936]

theorem small_of_critical {z σ : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent)
    (hs : σ ∈ Icc (0:ℝ) (1/100))
    (h : ∀ m ∈ critical, ‖aePrefixForce z σ 1 (small z σ) m‖ ≤ 1) :
    ValidWeights z σ (small z σ) := by
  obtain ⟨hw,hu⟩ := small_positive a b hs
  refine valid_small a b hs.1 hw hu ?_
  have sub : ∀ m ∈ canonical39Masks,
      m ∈ critical ∨ m ∈ Loose.masks ∨ m = 15 ∨ m ∈ ([63,127,15872,16128] : List ℕ) := by
    decide +kernel
  have u := zEvent_spec.1.2
  norm_num [zEventHi] at u
  obtain ⟨hl,ht,he⟩ := coarse_weights a b
  intro m hm
  rcases sub m hm with k | k | k | k
  · exact h m k
  · exact Loose.bounds (z := z) ⟨by linarith only [a],by linarith only [b,u]⟩ hs hl ht he m k
  · subst m
    exact fifteen_bound a b hs (tight_weights a b).1
  · exact middle_bounds a b hs m k

end Bellman.RightPilot
