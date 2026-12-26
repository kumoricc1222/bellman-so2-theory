import Bellman.RightPilot.Arc25.SmallDerivative
import Bellman.RightPilot.Arc25.SmallMiddle
import Bellman.RightPilot.Arc25.SmallLoose
import Bellman.RightPilot.Arc25.SmallFifteen
import Bellman.RightPilot.Arc25.SmallCoefficientBounds

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Arc25

private theorem small_mass_identity {z : ℝ} (a : 237/1000 ≤ z) (b : z ≤ 119/500) (σ : ℝ) :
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

/-- The moving small-angle weights on the shared segment. -/
theorem small_valid {z σ : ℝ} (a : 237/1000 ≤ z) (b : z ≤ 119/500)
    (hs : σ ∈ Icc (0:ℝ) (1/100)) : ValidWeights z σ (small z σ) := by
  have hz : z ∈ Icc (237/1000:ℝ) (119/500) := ⟨a,b⟩
  obtain ⟨hl,hn,he,h1,h2⟩ := SmallCoefficients.bounds hz
  obtain ⟨hl',hn',he'⟩ := SmallCritical.tight_bounds hz
  have ha : 0 ≤ legA z := Real.sqrt_nonneg _
  have h2' : 0 ≤ small z σ 2 := by
    change 0 ≤ nu z (yRoot z)-3/2*σ
    linarith only [hn.1,hs.2]
  have h0 : 92/100 ≤ small z σ 0 := by
    change 92/100 ≤ lam1 z (yRoot z)+lam2 z (yRoot z)+11/20*σ
    linarith only [hl.1,hs.1]
  have hw : ∀ i, 0 ≤ small z σ i := by
    intro i
    fin_cases i
    · exact le_trans (by norm_num) h0
    · change 0 ≤ nu z (yRoot z)+29/20*σ
      linarith only [hn.1,hs.1]
    · exact h2'
    · change 0 ≤ eta z (yRoot z)-11/50*σ
      linarith only [he.1,hs.2]
    · change 0 ≤ eta z (yRoot z)+legA z*(29/20)*σ
      exact add_nonneg (by linarith only [he.1]) (mul_nonneg (mul_nonneg ha (by norm_num)) hs.1)
  have hfirst : small z σ 3 ≤ small z σ 0 + legA z * small z σ 2 := by
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg ha h2'))
    apply le_trans _ h0
    change eta z (yRoot z)-11/50*σ ≤ _
    linarith only [he.2,hs.1]
  have hsecond : small z σ 4 ≤ legA z * small z σ 1 := by
    apply sub_nonneg.mp
    rw [split_slack]
    exact neg_nonneg.mpr h2
  have hmass : s26Mass z ≤ small z σ 0 + small z σ 1 + small z σ 2 := by
    have hp := mul_pos (legA_pos (show z < 1 by linarith only [b])) (legB_pos (show 0 < z by linarith only [a]))
    unfold s26Mass
    rw [div_le_iff₀ hp, small_mass_identity a b σ]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith only [hs.1]) hp.le)
  refine ⟨hw,hfirst,hsecond,hmass,?_⟩
  intro m hm
  have sub : ∀ m ∈ canonical39Masks, m ∈ SmallCritical.critical ∨
      m ∈ SmallLoose.masks ∨ m = 15 ∨ m ∈ ([63,127,15872,16128] : List ℕ) := by decide +kernel
  rcases sub m hm with h | h | h | h
  · exact SmallCritical.critical_bounds a b hs m h
  · exact SmallLoose.bounds ⟨a, by linarith only [b]⟩ hs hl hn he m h
  · subst m
    exact small_fifteen hz hs hl.1 hn h1 h2
  · exact SmallMiddle.bounds a b hs hl' hn' he' m h

end Bellman.RightPilot.Arc25

