import Bellman.Specialization.UniformCost
import Bellman.Analysis.CircleBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination

open Set Bellman.SO2 Bellman.General Bellman.Analysis Filter Topology
open scoped Real
noncomputable section
namespace Bellman.Specialization

theorem angle_parameters {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (π/4)) :
    0 < Real.cos t ∧ 0 ≤ Real.sin t ∧ Real.sin t ^ 2 ≤ 1/2 ∧
    legA (Real.sin t ^ 2) = Real.cos t ∧ legB (Real.sin t ^ 2) = Real.sin t := by
  have a : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ht.1,Real.pi_pos],by linarith [ht.2,Real.pi_pos]⟩
  have b := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])
  have s := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [ht.1,Real.pi_pos] : -(π/2) ≤ t) (by linarith [Real.pi_pos] : π/4 ≤ π/2) ht.2
  rw [Real.sin_pi_div_four] at s
  refine ⟨a,b,?_,?_,Real.sqrt_sq b⟩
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  · unfold legA
    rw [show 1 - Real.sin t ^ 2 = Real.cos t ^ 2 by linarith [Real.sin_sq_add_cos_sq t],
      Real.sqrt_sq a.le]

theorem chord_identity {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) (π/4))
    (hu : u ∈ Icc (0 : ℝ) (π/4)) :
    ‖cis t - cis u‖ = 2 * Real.sin (|t-u|/2) ∧
    |Real.sin (t-u)| ≤ ‖cis t - cis u‖ ∧
    |Real.cos t - Real.cos u| + |Real.sin t - Real.sin u| ≤ Real.sqrt 2 * ‖cis t - cis u‖ := by
  have xy : ‖cis t-cis u‖^2 =
      (Real.cos t-Real.cos u)^2 + (Real.sin t-Real.sin u)^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply,cis_re,cis_im]; ring
  have sq : ‖cis t-cis u‖^2 = 2-2*Real.cos (t-u) := by
    rw [xy,Real.cos_sub]; nlinarith [Real.sin_sq_add_cos_sq t,Real.sin_sq_add_cos_sq u]
  have hs : 0 ≤ Real.sin (|t-u|/2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by positivity) (by rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),abs_le]
                        constructor <;> linarith [Real.pi_pos,ht.1,ht.2,hu.1,hu.2])
  refine ⟨?_,?_,?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    have h := Real.cos_two_mul (|t-u|/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.cos_abs] at h
    nlinarith [Real.sin_sq_add_cos_sq (|t-u|/2)]
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (t-u),sq_nonneg (1-Real.cos (t-u))]
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),xy]
    nlinarith [sq_nonneg (|Real.cos t-Real.cos u|-|Real.sin t-Real.sin u|),
      sq_abs (Real.cos t-Real.cos u),sq_abs (Real.sin t-Real.sin u)]

/-- Combining each weight with its own normal gives a sharper bound. -/
theorem angle_cost_sine {γ : Curve} (hg : γ ∈ normalized) {n : ℂ} (hn : ‖n‖ = 1)
    {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) (π/4)) (hu : u ∈ Icc (0 : ℝ) (π/4)) :
    |supportCost (Real.cos t) (Real.sin t) (range γ) n -
      supportCost (Real.cos u) (Real.sin u) (range γ) n| ≤ |Real.sin (t-u)| := by
  obtain ⟨a,b,_⟩ := angle_parameters ht
  obtain ⟨c,d,_⟩ := angle_parameters hu
  have h := isCompact_range γ.continuous
  have e : (range γ).Nonempty := range_nonempty _
  let x (v : ℝ) := Real.sin v • firstNormal (Real.cos v) (Real.sin v)
  let y (v : ℝ) := Real.cos v • secondNormal (Real.cos v) (Real.sin v)
  have ex : ‖x t-x u‖ = |Real.sin (t-u)| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [Complex.sq_norm,Complex.normSq_apply,sq_abs,Real.sin_sub]
    simp [x,firstNormal,-Complex.ofReal_sin,-Complex.ofReal_cos]
    linear_combination (Real.sin t^2-Real.sin u^2) *
      (Real.cos_sq_add_sin_sq t - Real.cos_sq_add_sin_sq u)
  have ey : ‖y t-y u‖ = |Real.sin (t-u)| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [Complex.sq_norm,Complex.normSq_apply,sq_abs,Real.sin_sub]
    simp [y,secondNormal,-Complex.ofReal_sin,-Complex.ofReal_cos]
    linear_combination (Real.cos t^2-Real.cos u^2) *
      (Real.cos_sq_add_sin_sq t - Real.cos_sq_add_sin_sq u)
  have p := direction_delta hg (x t) (x u) n hn
  have q := direction_delta hg (y t) (y u) n hn
  rw [ex] at p
  rw [ey] at q
  simp only [x,y,mul_smul_comm,support_smul h e _ b,support_smul h e _ d,
    support_smul h e _ a.le,support_smul h e _ c.le] at p q
  simp only [supportCost,add_sub_add_right_eq_sub]
  rw [mul_comm (firstNormal _ _) n,mul_comm (secondNormal _ _) n,
    mul_comm (firstNormal (Real.cos u) _) n,mul_comm (secondNormal (Real.cos u) _) n,
    add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add p q).trans_eq (by ring))

theorem angle_cost_chord {γ : Curve} (hg : γ ∈ normalized) {n : ℂ} (hn : ‖n‖ = 1)
    {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) (π/4)) (hu : u ∈ Icc (0 : ℝ) (π/4)) :
    |supportCost (Real.cos t) (Real.sin t) (range γ) n -
      supportCost (Real.cos u) (Real.sin u) (range γ) n| ≤
      2 * Real.sqrt 2 * Real.sin (|t-u|/2) := by
  have h := chord_identity ht hu
  apply (angle_cost_sine hg hn ht hu).trans
  apply h.2.1.trans
  calc
    _ ≤ Real.sqrt 2 * ‖cis t - cis u‖ := le_mul_of_one_le_left (norm_nonneg _)
      (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2])
    _ = _ := by rw [h.1]; ring

end Bellman.Specialization

