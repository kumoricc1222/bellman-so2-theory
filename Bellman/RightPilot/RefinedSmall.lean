import Bellman.RightPilot.RefinedSmallDerivative
import Bellman.RightPilot.RefinedSmallMiddle
import Bellman.RightPilot.RefinedSmallLoose
import Bellman.RightPilot.RefinedSmallFifteen
import Bellman.RightPilot.RefinedCoefficientsCore
import Bellman.RightPilot.Weights
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Refined

private theorem mass_identity {z : ℝ} (a : 119/500 ≤ z) (b : z ≤ 6/25) (σ : ℝ) :
    (small z σ 0 + small z σ 1 + small z σ 2) * (legA z * legB z) =
      totalLength z + σ / 2 * (legA z * legB z) := by
  have l : 0 < z := by linarith only [a]
  have u : z < 3/4 := by linarith only [b]
  have h := raw_mass_identity l u (yRoot z)
  rw [(yRoot_spec l u).2, mul_zero, sub_zero] at h
  unfold totalLength
  rw [← h]
  have h2 : small z σ 2 = nu z (yRoot z) - 3/2 * σ := rfl
  rw [h2]
  simp only [small, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem initial {z : ℝ} (a : 119/500 ≤ z) (b : z ≤ 6/25) :
    ∀ m ∈ RefinedSmallDerivativeBase.masks, ‖aePrefixForce z 0 1 (small z 0) m‖ ≤ 1 := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [a],by linarith only [b]⟩
  have hu : z < 3/4 := by linarith only [b]
  intro m hm
  simp only [RefinedSmallDerivativeBase.masks, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · nlinarith only [small_norm_31 hz hu, norm_nonneg (aePrefixForce z 0 1 (small z 0) 31)]
  · nlinarith only [small_norm_255 hz hu, norm_nonneg (aePrefixForce z 0 1 (small z 0) 255)]
  · exact small_norm_1536_le hz hu (Extension.lam2_nonpos_extended a b)
      (core_nonneg ⟨by linarith only [a],b⟩)
  · nlinarith only [small_norm_1792 hz hu, norm_nonneg (aePrefixForce z 0 1 (small z 0) 1792)]

private theorem four_bounds {z σ : ℝ} (a : 119/500 ≤ z) (b : z ≤ 6/25)
    (hs : σ ∈ Icc (0:ℝ) (1/100)) :
    ∀ m ∈ RefinedSmallDerivativeBase.masks, ‖aePrefixForce z σ 1 (small z σ) m‖ ≤ 1 := by
  intro m hm
  let f (t : ℝ) := ‖aePrefixForce z t 1 (small z t) m‖ ^ 2
  have hd : AntitoneOn f (Icc (0:ℝ) (1/100)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro t ht
      obtain ⟨q,hq,_⟩ := RefinedSmallDerivative.critical_neg ⟨by linarith only [a],b⟩ ht m hm
      exact hq.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨q,hq,_⟩ := RefinedSmallDerivative.critical_neg ⟨by linarith only [a],b⟩ (interior_subset ht) m hm
      exact hq.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨q,hq,hlt⟩ := RefinedSmallDerivative.critical_neg ⟨by linarith only [a],b⟩ (interior_subset ht) m hm
      exact hq.deriv.le.trans hlt.le
  have hle := (hd (left_mem_Icc.mpr (by norm_num)) hs hs.1).trans
    (pow_le_one₀ (norm_nonneg _) (initial a b m hm))
  dsimp only [f] at hle
  nlinarith only [hle, norm_nonneg (aePrefixForce z σ 1 (small z σ) m)]

private def critical : List ℕ := [31,255,1536,1792,3584,3840,7680,7936]

private theorem critical_bounds {z σ : ℝ} (a : 119/500 ≤ z) (b : z ≤ 6/25)
    (hs : σ ∈ Icc (0:ℝ) (1/100)) :
    ∀ m ∈ critical, ‖aePrefixForce z σ 1 (small z σ) m‖ ≤ 1 := by
  obtain ⟨e₁,e₂,e₃,e₄⟩ := small_mask_1792 z σ 1 (small z σ)
  intro m hm
  simp only [critical,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact four_bounds a b hs _ (by decide)
  · exact four_bounds a b hs _ (by decide)
  · exact four_bounds a b hs _ (by decide)
  · exact four_bounds a b hs _ (by decide)
  · rw [e₃]; exact four_bounds a b hs _ (by decide)
  · rw [e₁]; exact four_bounds a b hs _ (by decide)
  · rw [e₄]; exact four_bounds a b hs _ (by decide)
  · rw [e₂]; exact four_bounds a b hs _ (by decide)

/-- The explicit small-angle weights are valid on the lower extension slab. -/
theorem small_valid {z σ : ℝ} (a : 119/500 ≤ z) (b : z ≤ 6/25)
    (hs : σ ∈ Icc (0:ℝ) (1/100)) : ValidWeights z σ (small z σ) := by
  have hz : z ∈ Icc (238/1000:ℝ) (6/25) := ⟨by linarith only [a],b⟩
  obtain ⟨hl,hn,he,_,_,_⟩ := bounds hz
  have ha : 0 ≤ legA z := Real.sqrt_nonneg _
  have h2 : 0 ≤ small z σ 2 := by
    change 0 ≤ nu z (yRoot z)-3/2*σ
    linarith only [hn.1,hs.2]
  have h0 : 9301/10000 ≤ small z σ 0 := by
    change 9301/10000 ≤ lam1 z (yRoot z)+lam2 z (yRoot z)+11/20*σ
    linarith only [hl.1,hs.1]
  have hw : ∀ i, 0 ≤ small z σ i := by
    intro i
    fin_cases i
    · exact le_trans (by norm_num) h0
    · change 0 ≤ nu z (yRoot z)+29/20*σ
      linarith only [hn.1,hs.1]
    · exact h2
    · change 0 ≤ eta z (yRoot z)-11/50*σ
      linarith only [he.1,hs.2]
    · change 0 ≤ eta z (yRoot z)+legA z*(29/20)*σ
      exact add_nonneg (by linarith only [he.1]) (mul_nonneg (mul_nonneg ha (by norm_num)) hs.1)
  have hfirst : small z σ 3 ≤ small z σ 0 + legA z * small z σ 2 := by
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg ha h2))
    apply le_trans _ h0
    change eta z (yRoot z)-11/50*σ ≤ _
    linarith only [he.2,hs.1]
  have hsecond : small z σ 4 ≤ legA z * small z σ 1 := by
    apply sub_nonneg.mp
    rw [split_slack]
    exact neg_nonneg.mpr (Extension.lam2_nonpos_extended a b)
  have hmass : s26Mass z ≤ small z σ 0 + small z σ 1 + small z σ 2 := by
    have hp := mul_pos (legA_pos (show z < 1 by linarith only [b])) (legB_pos (show 0 < z by linarith only [a]))
    unfold s26Mass
    rw [div_le_iff₀ hp, mass_identity a b σ]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith only [hs.1]) hp.le)
  refine ⟨hw,hfirst,hsecond,hmass,?_⟩
  intro m hm
  have sub : ∀ m ∈ canonical39Masks, m ∈ critical ∨
      m ∈ RefinedLoose.masks ∨ m = 15 ∨ m ∈ ([63,127,15872,16128] : List ℕ) := by decide +kernel
  rcases sub m hm with h | h | h | h
  · exact critical_bounds a b hs m h
  · exact RefinedLoose.bounds ⟨by linarith only [a],by linarith only [b]⟩ hs hl hn he m h
  · subst m
    exact refined_fifteen_bound a b hs
  · exact refined_middle_bounds a b hs m h

end Bellman.RightPilot.Refined
