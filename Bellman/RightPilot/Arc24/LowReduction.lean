import Bellman.RightPilot.Arc24.LeftPrice
import Bellman.RightPilot.Arc24.Exact

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Arc24.Joined

/-- The remaining flat-hull comparison needs just the uniform length
ceiling on the left chart. -/
theorem flat_low {z : ℝ} (lo : Prefix.event ≤ z) (hi : z ≤ 21/100) :
    value z ≤ 1 := by
  have h := Prefix.event_spec.1.1.trans_le lo
  have ha : legA z ≤ 9/10 := by
    nlinarith only [h,legA_sq (by linarith only [hi] : z ≤ 1)]
  have hb : legB z ≤ 1/2 := by
    nlinarith only [hi,legB_sq (by linarith only [h] : 0 ≤ z)]
  have hp : 0 < legA z := legA_pos (by linarith only [hi])
  have hq : 0 < legB z := legB_pos (by linarith only [h])
  have hr := mul_le_mul ha hb hq.le (by norm_num)
  exact (mul_le_mul_of_nonneg_left (MassCap.left_price lo hi)
    (mul_nonneg hp.le hq.le)).trans (by linarith only [hr])

/-- Assemble the left chart with the same competing-curve quantifier. -/
theorem optimal_low_of_certificates {z : ℝ} (lo : Prefix.event ≤ z) (hi : z ≤ 21/100)
    (first : ∀ g < 8, Refined.FixedAt z (mass z) g)
    (moving_low : ∀ σ ∈ Icc (0:ℝ) (513/1000), ∃ w, ValidFor z σ (mass z) w)
    (last : ∀ g ∈ [8,9,10,11], Refined.DirectAt z (mass z) g) :
    Solves z (candidate z).toContinuousMap (value z) := by
  have h := Prefix.event_spec.1.1.trans_le lo
  have hz : z ∈ geometric :=
    ⟨by linarith only [h], by linarith only [hi,Continue25.Contact.threshold_spec.1.1]⟩
  have hfin : ∀ g < 12, Refined.FixedAt z (mass z) g ∨ Refined.DirectAt z (mass z) g := by
    intro g hg
    by_cases h8 : g < 8
    · exact Or.inl (first g h8)
    · exact Or.inr (last g (by simp; omega))
  have hs := Refined.lower_of_groups_at (z := z) (M := mass z)
    (by linarith only [h]) (by linarith only [hi]) (flat_low lo hi) hfin
    (fun σ hσ => moving_low σ ⟨hσ.1,hσ.2.trans (Refined.angle_bound (by linarith only [hi]))⟩)
  have hl : length (candidate z).toContinuousMap = optimum z := by
    refine le_antisymm (le_sInf ?_)
      (sInf_le ⟨_,candidate_escapes hz,candidate_rectifiable hz,rfl⟩)
    rintro _ ⟨γ,he,hγ,rfl⟩
    rw [candidate_length hz]
    exact hs γ hγ he
  exact of_attained (by linarith only [h]) (by linarith only [hi])
    (candidate_escapes hz) hl (hl.symm.trans (candidate_length hz))

end Bellman.RightPilot.Arc24.Joined
