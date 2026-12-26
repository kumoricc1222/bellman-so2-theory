import Bellman.RightPilot.RefinedMiddleReal
import Bellman.RightPilot.RefinedCoefficients
import Bellman.RightPilot.Extension
import Bellman.RightPilot.ExtensionDeriv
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
theorem refined_middle_bounds {z σ : ℝ} (a : 119/500 ≤ z) (b : z ≤ 6/25) (hs : σ ∈ Icc (0:ℝ) (1/100)) :
    ∀ m ∈ ([63,127,15872,16128] : List ℕ), ‖aePrefixForce z σ 1 (small z σ) m‖ ≤ 1 := by
  have hu := b
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have ha : legA z ∈ Icc (87/100:ℝ) (873/1000) := by
    have u : z ≤ 6/25 := b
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
  obtain ⟨hl,ht,he,_,hx,hd⟩ := Refined.bounds (show z ∈ Icc (238/1000:ℝ) (6/25) from ⟨by linarith only [a],b⟩)
  have spl : eta z (yRoot z) ≤ legA z * nu z (yRoot z) := by
    have hh := Extension.lam2_nonpos_extended (by linarith only [a]) b
    exact sub_nonpos.mp hh
  obtain ⟨h₁,h₂,h₃⟩ := RefinedMiddle.estimate ha hb (z := z) ⟨by linarith only [a],by linarith only [b]⟩ hs
    hl ht he hd hcos hsin spl hx (init255 hz (by linarith only [a,b]))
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


end Bellman.RightPilot

