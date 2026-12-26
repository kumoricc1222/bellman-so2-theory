import Bellman.RightPilot.Extension
import Bellman.RightPilot.Weights

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Refined
noncomputable section

/-- The dependence on a = √(1-z) preserves useful slack for the fixed gates.
The maximal value also suffices for all proposed large-angle weights. -/
def cap (a : ℝ) := 20966/10000 - 3*(872927/1000000-a)

private def residualSq (a y : ℝ) :=
  cap a ^ 2 * a^2 * (1-a^2) -
    (2*(357/1000)+1) *
      (2*((1-a^2)*y^2+(1-a)^2)/(357/1000) + ((y-a*(2*a-1))^2+(1-a^2)*(2*a-1)^2))

private theorem ends {a : ℝ} (ha : a ∈ Icc (8717/10000:ℝ) (872927/1000000)) :
    0 ≤ residualSq a (2777/10000) ∧ 0 ≤ residualSq a (2803/10000) := by
  let t := 872927/1000000-a
  have ht : 0 ≤ t := sub_nonneg.mpr ha.2
  have ht' : t ≤ 2/1000 := by dsimp only [t]; linarith only [ha.1]
  rw [show a = 872927/1000000-t by dsimp [t]; ring]
  clear_value t
  have ht1 : t ≤ 1 := ht'.trans (by norm_num)
  have h₂ : t^2 ≤ (2/1000)*t := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_right ht' ht
  have h₄ : t^4 ≤ t^2 := pow_le_pow_of_le_one ht ht1 (by decide)
  have h₆ : t^6 ≤ t^2 := pow_le_pow_of_le_one ht ht1 (by decide)
  have h₃ : 0 ≤ t^3 := pow_nonneg ht _
  have h₅ : 0 ≤ t^5 := pow_nonneg ht _
  unfold residualSq cap
  constructor <;> ring_nf <;> linarith only [ht,h₂,h₃,h₄,h₅,h₆]

private theorem inside {a y : ℝ} (ha : a ∈ Icc (8717/10000:ℝ) (872927/1000000))
    (hy : y ∈ Icc (2777/10000:ℝ) (2803/10000)) : 0 ≤ residualSq a y := by
  obtain ⟨l,r⟩ := ends ha
  have h₁ := mul_nonneg (sub_nonneg.mpr hy.2) l
  have h₂ := mul_nonneg (sub_nonneg.mpr hy.1) r
  have h₃ := mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)
  have ha' : 0 ≤ 1-a^2 := by
    exact sub_nonneg.mpr (pow_le_one₀ (by linarith only [ha.1]) (by linarith only [ha.2]))
  have h₄ := mul_nonneg ha' h₃
  unfold residualSq at h₁ h₂ ⊢
  linarith only [h₁,h₂,h₃,h₄]

/-- Weighted Cauchy with ratio 357/1000, followed by a chord bound
in the root variable. No differentiation of the optimum is required. -/
theorem mass_cap {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25) :
    s26Mass z ≤ cap (legA z) ∧ cap (legA z) ≤ 20966/10000 := by
  have hz0 : 0 < z := by linarith only [lo]
  have hz1 : z < 1 := by linarith only [hi]
  have ha : legA z ∈ Icc (8717/10000:ℝ) (872927/1000000) :=
    ⟨(Real.le_sqrt (by norm_num) (by linarith : 0 ≤ 1-z)).2 (by linarith only [hi]),
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [lo]⟩⟩
  have hy := Extension.root_bounds (z := z) ⟨by linarith only [lo],hi⟩
  have hw := inside ha hy
  have he : 1-legA z^2 = z := by linarith only [legA_sq hz1.le]
  unfold residualSq at hw
  rw [he] at hw
  let A := A0 z (yRoot z)
  let B := B0 z (yRoot z)
  have sq : (2*A+B)^2 ≤ (2*(357/1000)+1)*(2*A^2/(357/1000)+B^2) := by
    linarith only [sq_nonneg (A-(357/1000)*B)]
  have hu : (2*A+B)^2 ≤ (cap (legA z)*(legA z*legB z))^2 := by
    apply sq.trans
    dsimp only [A,B]
    rw [A0_sq hz0.le,B0_sq hz0.le,mul_pow,mul_pow,legB_sq hz0.le]
    unfold d k
    linarith only [hw]
  have pos : 0 ≤ cap (legA z) := by unfold cap; linarith only [ha.1]
  have hab := mul_pos (legA_pos hz1) (legB_pos hz0)
  constructor
  · unfold s26Mass
    apply (div_le_iff₀ hab).mpr
    exact (sq_le_sq₀ (show 0 ≤ 2*A+B from add_nonneg
      (mul_nonneg (by norm_num) (A0_pos hz0 hz1.le _).le) (B0_pos hz0 (by linarith) _).le)
      (mul_nonneg pos hab.le)).mp hu
  · unfold cap; linarith only [ha.2]

end
end Bellman.RightPilot.Refined
