import Bellman.RightPilot.Columns
import Bellman.SO2.S26.AdaptiveEdgeGeometry

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot

private def bit (m i : ℕ) : ℝ := if m.testBit i then 1 else 0

private lemma triple (m i j k : ℕ) (u v t : ℂ) (h : u + v + t = 0) :
    pick3 m i j k u v t = bit m i • u + bit m j • v + bit m k • t := by
  unfold pick3 bit
  split_ifs <;> simp <;> linear_combination -h

private lemma pair (m i j : ℕ) (v : ℂ) :
    pick2 m i j v = bit m i • v - bit m j • v := by
  unfold pick2 bit
  split_ifs <;> simp

private lemma prefix_expand (z σ : ℝ) (w : Fin 5 → ℝ) (m : ℕ) :
    aePrefixForce z σ 1 w m =
      ∑ i : Fin 15, bit m i.val • aeSource z σ 1 w i := by
  unfold aePrefixForce
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold bit
  split <;> simp

private lemma sum15 (g : Fin 15 → ℂ) :
    (∑ i, g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 +
      g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 := by
  have h : (Finset.univ : Finset (Fin 15)).val =
      ↑([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] : List (Fin 15)) := by decide
  simp [Finset.sum, h, add_assoc]

private lemma sum5 (g : Fin 5 → ℂ) :
    (∑ i, g i) = g 0 + g 1 + g 2 + g 3 + g 4 := by
  have h : (Finset.univ : Finset (Fin 5)).val =
      ↑([0, 1, 2, 3, 4] : List (Fin 5)) := by decide
  simp [Finset.sum, h, add_assoc]

set_option maxHeartbeats 3000000 in
/-- A uniform identity for every mask and weights, with no numerical hypotheses. -/
theorem prefix_columns {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (σ : ℝ)
    (w : Fin 5 → ℝ) (m : ℕ) :
    aePrefixForce z σ 1 w m = ∑ i : Fin 5, w i • columns z σ m i := by
  have h3c : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two,
      Real.sin_pi, neg_zero]
  have h3s : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add_pi_div_two, Real.cos_pi]
  rw [prefix_expand, sum15, sum5]
  dsimp [aeSource, columns]
  rw [triple, triple, triple, pair, pair]
  · apply Complex.ext
    · simp [Complex.smul_re, Complex.smul_im, cis_re, cis_im, Real.cos_add,
        Real.sin_add, Real.cos_sub, Real.sin_sub, S28.theta_sin hz, S28.theta_cos hz, h3c, h3s]
      linear_combination (norm := ring!) -(w 0 * bit m 9) * legA_sq hz.2.le - (w 0 * bit m 4) * legB_sq hz.1.le
    · simp [Complex.smul_re, Complex.smul_im, cis_re, cis_im, Real.cos_add,
        Real.sin_add, Real.cos_sub, Real.sin_sub, S28.theta_sin hz, S28.theta_cos hz, h3c, h3s]
      ring!
  all_goals apply Complex.ext <;> simp <;> ring

end Bellman.RightPilot
