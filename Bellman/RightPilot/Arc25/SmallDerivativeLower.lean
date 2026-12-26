import Bellman.RightPilot.Arc25.SmallDerivativeBase
import Bellman.RightPilot.Weights
import Bellman.RightPilot.SmallUnit

open Set Bellman.SO2 Bellman.SO2.S26
open Bellman.RightPilot.Arc25.SmallCoefficients
namespace Bellman.RightPilot.Arc25.SmallCritical

theorem tight_bounds_of_checks
    (cr : ∀ j, check j = true) (cc : ∀ q, CoeffOK q)
    {z : ℝ} (hz : z ∈ Icc (237/1000:ℝ) (119/500)) :
    lam1 z (yRoot z)+lam2 z (yRoot z) ∈ Icc (92425/100000:ℝ) (93491/100000) ∧
    nu z (yRoot z) ∈ Icc (58084/100000:ℝ) (58728/100000) ∧
    eta z (yRoot z) ∈ Icc (48422/100000:ℝ) (48738/100000) := by
  obtain ⟨j,hj⟩ := SmallCoefficients.cover hz
  let q : Fin 4 := ⟨j.val / 10, by omega⟩
  let i : Fin 10 := ⟨j.val % 10, by omega⟩
  have heq : slot q i = j := Fin.ext (by simp only [slot, q, i]; omega)
  have h := cc q i
  dsimp only at h
  rw [heq] at h
  have hy := root_window j hj (cr j)
  have hl := h.1.sound hj hy
  have hn := h.2.1.sound hj hy
  have he := h.2.2.sound hj hy
  rw [Scalar.L_val] at hl
  rw [Scalar.nuExpr_val] at hn
  rw [Scalar.etaExpr_val] at he
  have upper (r : Fin 4) :
      Icc ((CL r).lo : ℝ) ((CL r).hi : ℝ) ⊆ Icc (92425/100000:ℝ) (93491/100000) ∧
      Icc ((CN r).lo : ℝ) ((CN r).hi : ℝ) ⊆ Icc (58084/100000:ℝ) (58728/100000) ∧
      Icc ((CE r).lo : ℝ) ((CE r).hi : ℝ) ⊆ Icc (48422/100000:ℝ) (48738/100000) := by
    fin_cases r <;> refine ⟨Icc_subset_Icc ?_ ?_, Icc_subset_Icc ?_ ?_, Icc_subset_Icc ?_ ?_⟩ <;>
      norm_num [CL,CN,CE]
  exact ⟨(upper q).1 hl,(upper q).2.1 hn,(upper q).2.2 he⟩

variable (cr : ∀ j, check j = true)
include cr

private theorem coarse {z : ℝ} (hz : z ∈ Icc (237/1000:ℝ) (119/500)) :
    -(37/1000:ℝ) ≤ lam2 z (yRoot z) ∧ lam2 z (yRoot z) ≤ 0 := by
  obtain ⟨j,hj⟩ := SmallCoefficients.cover hz
  obtain ⟨hL,_,_,h1,h2⟩ := cell_bounds j hj (cr j)
    (by linarith only [hz.1]) (by linarith only [hz.2])
  exact ⟨by linarith only [hL.1,h1],h2⟩

private theorem core_nonneg {z : ℝ} (hz : z ∈ Icc (237/1000 : ℝ) (119/500)) :
    0 ≤ 2 * (legB z * yRoot z / A0 z (yRoot z)) + lam2 z (yRoot z) := by
  have hz0 : 0 < z := by linarith [hz.1]
  have hz1 : z ≤ 1 := by linarith [hz.2]
  have hy := yRoot_mem_slab (show (1/5 : ℝ) ≤ z by linarith [hz.1])
    (show z ≤ (1/4 : ℝ) by linarith [hz.2])
  have hl := (coarse cr hz).1
  have hb : (1/4 : ℝ) ≤ legB z := by
    unfold legB
    apply (Real.le_sqrt (by norm_num) hz0.le).2
    linarith [hz.1]
  have ha : (1/2 : ℝ) ≤ legA z := by
    unfold legA
    apply (Real.le_sqrt (by norm_num) (by linarith [hz.2])).2
    linarith [hz.2]
  have ha' : legA z ≤ 1 := by
    unfold legA
    apply (Real.sqrt_le_iff).2
    constructor <;> linarith
  have hy2 : (yRoot z)^2 ≤ (3/8 : ℝ)^2 := by
    nlinarith [hy.1, hy.2]
  have hz2 : z * (yRoot z)^2 ≤ (1/4 : ℝ)*(3/8)^2 :=
    mul_le_mul (show z ≤ (1/4 : ℝ) by linarith [hz.2]) hy2
      (sq_nonneg _) (by norm_num)
  have hA : A0 z (yRoot z) ≤ 1 := by
    unfold A0
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · unfold d
      nlinarith [hz2]
  have hAp := A0_pos hz0 hz1 (yRoot z)
  have hby : (1/16 : ℝ) ≤ legB z * yRoot z := by
    have hh := mul_le_mul hb hy.1 (by norm_num : (0 : ℝ) ≤ 1/4)
      (show 0 ≤ legB z by linarith)
    nlinarith only [hh]
  have hdiv : (1/16 : ℝ) ≤ legB z * yRoot z / A0 z (yRoot z) := by
    apply (le_div_iff₀ hAp).2
    linarith
  linarith

private theorem initial {z : ℝ} (a : 237/1000 ≤ z) (b : z ≤ 119/500) :
    ∀ m ∈ RefinedSmallDerivativeBase.masks, ‖aePrefixForce z 0 1 (small z 0) m‖ ≤ 1 := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [a],by linarith only [b]⟩
  have hu : z < 3/4 := by linarith only [b]
  intro m hm
  simp only [RefinedSmallDerivativeBase.masks, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · nlinarith only [small_norm_31 hz hu, norm_nonneg (aePrefixForce z 0 1 (small z 0) 31)]
  · nlinarith only [small_norm_255 hz hu, norm_nonneg (aePrefixForce z 0 1 (small z 0) 255)]
  · exact small_norm_1536_le hz hu (coarse cr ⟨a,b⟩).2
      (core_nonneg cr ⟨a,b⟩)
  · nlinarith only [small_norm_1792 hz hu, norm_nonneg (aePrefixForce z 0 1 (small z 0) 1792)]


variable (cc : ∀ q, CoeffOK q) (cd : ∀ q, DerivOK q)
include cc cd

private theorem four_bounds {z σ : ℝ} (a : 237/1000 ≤ z) (b : z ≤ 119/500)
    (hs : σ ∈ Icc (0:ℝ) (1/100)) :
    ∀ m ∈ RefinedSmallDerivativeBase.masks, ‖aePrefixForce z σ 1 (small z σ) m‖ ≤ 1 := by
  intro m hm
  let f (t : ℝ) := ‖aePrefixForce z t 1 (small z t) m‖ ^ 2
  have hd : AntitoneOn f (Icc (0:ℝ) (1/100)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro t ht
      obtain ⟨q,hq,_⟩ := critical_neg_of_checks cr cc cd ⟨a,b⟩ ht m hm
      exact hq.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨q,hq,_⟩ := critical_neg_of_checks cr cc cd ⟨a,b⟩ (interior_subset ht) m hm
      exact hq.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨q,hq,hlt⟩ := critical_neg_of_checks cr cc cd ⟨a,b⟩ (interior_subset ht) m hm
      exact hq.deriv.le.trans hlt.le
  have hle := (hd (left_mem_Icc.mpr (by norm_num)) hs hs.1).trans
    (pow_le_one₀ (norm_nonneg _) (initial cr a b m hm))
  dsimp only [f] at hle
  nlinarith only [hle, norm_nonneg (aePrefixForce z σ 1 (small z σ) m)]

def critical : List ℕ := [31,255,1536,1792,3584,3840,7680,7936]

theorem critical_bounds_of_checks {z σ : ℝ} (a : 237/1000 ≤ z) (b : z ≤ 119/500)
    (hs : σ ∈ Icc (0:ℝ) (1/100)) :
    ∀ m ∈ critical, ‖aePrefixForce z σ 1 (small z σ) m‖ ≤ 1 := by
  obtain ⟨e₁,e₂,e₃,e₄⟩ := small_mask_1792 z σ 1 (small z σ)
  intro m hm
  simp only [critical,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact four_bounds cr cc cd a b hs _ (by decide)
  · exact four_bounds cr cc cd a b hs _ (by decide)
  · exact four_bounds cr cc cd a b hs _ (by decide)
  · exact four_bounds cr cc cd a b hs _ (by decide)
  · rw [e₃]; exact four_bounds cr cc cd a b hs _ (by decide)
  · rw [e₁]; exact four_bounds cr cc cd a b hs _ (by decide)
  · rw [e₄]; exact four_bounds cr cc cd a b hs _ (by decide)
  · rw [e₂]; exact four_bounds cr cc cd a b hs _ (by decide)

end Bellman.RightPilot.Arc25.SmallCritical
