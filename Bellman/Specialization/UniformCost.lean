import Bellman.Specialization.Coordinates
open Set Bellman.General Bellman.SO2 Bellman.Analysis
noncomputable section
namespace Bellman.Specialization

theorem zero_cost (S : Set ℂ) (n : ℂ) :
    supportCost 1 0 S n = breadth S n := by
  have e : secondNormal 1 0 = -1 := by apply Complex.ext <;> simp [secondNormal]
  simp [supportCost,e,breadth,add_comm]

/-- Lipschitz estimate before minimizing, with the same normal label on
both sides. The endpoint where one side vanishes is included. -/
theorem angle_cost_bound {γ : Curve} (hg : γ ∈ normalized) {n : ℂ} (hn : ‖n‖ = 1)
    {t u : ℝ} (ha : 0 ≤ Real.cos t) (hb : 0 ≤ Real.sin t) :
    |supportCost (Real.cos t) (Real.sin t) (range γ) n -
      supportCost (Real.cos u) (Real.sin u) (range γ) n| ≤ Real.sqrt 2 * |t-u| := by
  let a := Real.cos t
  let b := Real.sin t
  let c := Real.cos u
  let d := Real.sin u
  let h := fun x => support (range γ) (n*x)
  have ss : a^2 + b^2 = 1 := Real.cos_sq_add_sin_sq t
  have sq : c^2 + d^2 = 1 := Real.cos_sq_add_sin_sq u
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have tri : a + b ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2,sq_nonneg (a-b)]
  have chord : ‖cis t - cis u‖ ≤ |t-u| := by
    simpa [arcAt,dist_eq_norm] using dist_arcAt_le 0 1 u t
  have xy : ‖cis t - cis u‖^2 = (a-c)^2 + (b-d)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [cis_re,cis_im,a,b,c,d]; ring
  have sum : |a-c|+|b-d| ≤ Real.sqrt 2 * |t-u| := by
    apply le_trans _ (mul_le_mul_of_nonneg_left chord (Real.sqrt_nonneg 2))
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,rt,xy]
    nlinarith [sq_nonneg (|a-c|-|b-d|),sq_abs (a-c),sq_abs (b-d)]
  have e1 : ‖firstNormal a b - firstNormal c d‖ = ‖cis t - cis u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [xy,Complex.sq_norm,Complex.normSq_apply]
    simp [firstNormal]; ring
  have e2 : ‖secondNormal a b - secondNormal c d‖ = ‖cis t - cis u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [xy,Complex.sq_norm,Complex.normSq_apply]
    simp [secondNormal]; ring
  have hz : h 0 = 0 := by
    obtain ⟨x,_,he⟩ := support_attained (isCompact_range γ.continuous) (range_nonempty _) (n*0)
    simp [h,← he,dot]
  have step (v w : ℂ) (e : ‖v-w‖ = ‖cis t-cis u‖) (hw : ‖w‖ = 1)
      (p q : ℝ) (hp : 0 ≤ p) :
      |p*h v - q*h w| ≤ p*(|t-u|/2) + |p-q|/2 := by
    have hd : |h v - h w| ≤ |t-u|/2 := by
      have z := direction_delta hg v w n hn
      rw [e] at z
      exact z.trans (by linarith)
    have h0 : |h w - h 0| ≤ ‖w-0‖/2 := direction_delta hg w 0 n hn
    rw [hz,sub_zero,sub_zero,hw] at h0
    rw [show p*h v - q*h w = p*(h v-h w)+(p-q)*h w by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hp]
    exact add_le_add (mul_le_mul_of_nonneg_left hd hp)
      ((mul_le_mul_of_nonneg_left h0 (abs_nonneg _)).trans_eq (by ring))
  have f := step _ _ e1 (rotate sq).1 b d hb
  have g := step _ _ e2 (rotate sq).2.1 a c ha
  simp only [supportCost,add_sub_add_right_eq_sub]
  rw [mul_comm (firstNormal _ _) n,mul_comm (secondNormal _ _) n,
    mul_comm (firstNormal (Real.cos u) _) n,mul_comm (secondNormal (Real.cos u) _) n]
  change |b*h (firstNormal a b) + a*h (secondNormal a b) -
    (d*h (firstNormal c d) + c*h (secondNormal c d))| ≤ _
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add f g).trans
  linarith [mul_le_mul_of_nonneg_right tri (abs_nonneg (t-u))]

end Bellman.Specialization
