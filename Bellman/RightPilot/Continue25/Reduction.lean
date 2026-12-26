import Bellman.RightPilot.Continue25.Fixed
import Bellman.RightPilot.RefinedFixed

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Continue25

/-- The fourth fixed group has a single window, so its threshold also
controls the degenerate case of a hull with zero width. -/
theorem flat_cap {z M : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 237/1000)
    (h : Fixed.CapAt z M 4) : legA z * legB z * M ≤ 1 := by
  have hm : M ≤ 424807/200000 := by
    have hm' := h (21/100,237/1000,424807/200000) (by decide +kernel)
      (by norm_num; exact lo) (by norm_num; exact hi)
    norm_num at hm'
    exact hm'
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [lo],by linarith only [hi]⟩
  have ha : legA z ≤ 9/10 := by nlinarith only [lo,legA_sq hz.2.le]
  have hb : legB z ≤ 1/2 := by nlinarith only [hi,legB_sq hz.1.le]
  have hp := mul_le_mul ha hb (legB_pos hz.1).le (by norm_num)
  exact (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (legA_pos hz.2).le (legB_pos hz.1).le)).trans (by linarith only [hp])

/-- The same reduction applies on both sides of the extra-segment event.
No formula for the mass of the three-segment path occurs in its hypotheses. -/
theorem lower {z M : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 237/1000)
    (prices : ∀ g < 8, Fixed.CapAt z M g)
    (last : ∀ g ∈ [8,9,10,11], Refined.DirectAt z M g)
    (moving : ∀ σ ∈ Icc (0:ℝ) (513/1000), ∃ w, ValidFor z σ M w)
    (γ : Curve) (hγ : Rectifiable γ) (he : EscapesAt z γ) :
    legA z * legB z * M ≤ (length γ).toReal := by
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [lo],by linarith only [hi]⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal hγ]
  refine Refined.lower_of_groups_at (by linarith only [lo]) (by linarith only [hi])
    (flat_cap lo hi (prices 4 (by decide))) ?_ ?_ γ hγ he
  · intro g hg
    by_cases h : g < 8
    · exact Or.inl (Fixed.fixed_all hz (by norm_num; exact lo) (by norm_num; exact hi)
        prices g h)
    · exact Or.inr (last g (by simp; omega))
  · exact fun σ hs => moving σ ⟨hs.1,hs.2.trans
      (Refined.angle_bound (by linarith only [hi]))⟩

theorem solves {z M : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ 237/1000)
    (prices : ∀ g < 8, Fixed.CapAt z M g)
    (last : ∀ g ∈ [8,9,10,11], Refined.DirectAt z M g)
    (moving : ∀ σ ∈ Icc (0:ℝ) (513/1000), ∃ w, ValidFor z σ M w)
    (c : Curve) (hr : Rectifiable c) (hc : EscapesAt z c)
    (len : (length c).toReal = legA z * legB z * M) :
    Solves z c (legA z * legB z * M) := by
  have e : length c = ENNReal.ofReal (legA z * legB z * M) := by
    rw [← len,ENNReal.ofReal_toReal hr]
  have opt : length c = optimum z := by
    refine le_antisymm (le_sInf ?_) (sInf_le ⟨c,hc,hr,rfl⟩)
    rintro _ ⟨γ,he,hγ,rfl⟩
    rw [e]
    exact (ENNReal.ofReal_le_ofReal (lower lo hi prices last moving γ hγ he)).trans
      (ENNReal.ofReal_toReal hγ).le
  exact of_attained (by linarith only [lo]) (by linarith only [hi]) hc opt (opt.symm.trans e)

end Bellman.RightPilot.Continue25
