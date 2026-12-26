import Bellman.RightPilot.Arc25.ZSlope

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Arc25
noncomputable section

private def margin (a : ℝ) : ℝ :=
  (21/10)^2 * a^2 * (1-a^2) - (2*(357/1000)+1) *
    (2*((1-a^2)*(7/25)^2+(1-a)^2)/(357/1000) +
      (((7/25)-a*(2*a-1))^2+(1-a^2)*(2*a-1)^2))

private theorem margin_nonneg {a : ℝ}
    (ha : a ∈ Icc (872926/1000000:ℝ) (873499/1000000)) : 0 ≤ margin a := by
  let t := (873499/1000000:ℝ)-a
  have ht : 0 ≤ t := sub_nonneg.mpr ha.2
  have ht' : t ≤ 1/1000 := by dsimp only [t]; linarith only [ha.1]
  have ht1 : t ≤ 1 := ht'.trans (by norm_num)
  have h₂ : t^2 ≤ (1/1000)*t := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_right ht' ht
  have h₄ : t^4 ≤ t^2 := pow_le_pow_of_le_one ht ht1 (by decide)
  have h₃ : 0 ≤ t^3 := pow_nonneg ht _
  rw [show a = 873499/1000000-t by dsimp [t]; ring]
  clear_value t
  unfold margin
  ring_nf
  linarith only [ht,h₂,h₄,h₃]

/-- A fixed trial value of the scalar minimization and weighted Cauchy
bound the mass uniformly over the shared interval. -/
theorem shared_mass_bound {z : ℝ} (lo : 237/1000 ≤ z) (hi : z ≤ 119/500) :
    s26Mass z ≤ 21/10 := by
  have hz : 0 < z := by linarith only [lo]
  have hz' : z < 3/4 := by linarith only [hi]
  have ha0 := legA_sq (show z ≤ 1 by linarith only [hz'])
  have ha : legA z ∈ Icc (872926/1000000:ℝ) (873499/1000000) := by
    have hp := legA_pos (show z < 1 by linarith only [hz'])
    exact ⟨by nlinarith only [ha0,hp,hi],by nlinarith only [ha0,hp,lo]⟩
  have hm := margin_nonneg ha
  have he : 1-(legA z)^2 = z := by linarith only [ha0]
  have hs : 0 ≤ (21/10:ℝ)^2 * (legA z)^2 * z - (2*(357/1000)+1) *
      (2*(A0 z (7/25))^2/(357/1000)+(B0 z (7/25))^2) := by
    unfold margin at hm
    rw [he] at hm
    rw [A0_sq hz.le, B0_sq hz.le]
    have hk : legA z * k z = 2*(1-z)-legA z := by
      unfold k
      nlinarith only [ha0]
    unfold d at *
    unfold k at *
    nlinarith only [hm,ha0]
  have hc : (2*A0 z (7/25)+B0 z (7/25))^2 ≤
      (2*(357/1000)+1)*(2*(A0 z (7/25))^2/(357/1000)+(B0 z (7/25))^2) := by
    linarith only [sq_nonneg (A0 z (7/25)-(357/1000)*B0 z (7/25))]
  have hab := mul_pos (legA_pos (show z < 1 by linarith only [hz'])) (legB_pos hz)
  have hh : (2*A0 z (7/25)+B0 z (7/25))^2 ≤ ((21/10)* (legA z*legB z))^2 := by
    rw [mul_pow (21/10:ℝ), mul_pow (legA z), legB_sq hz.le]
    nlinarith only [hc,hs]
  have hp : 0 ≤ 2*A0 z (7/25)+B0 z (7/25) :=
    add_nonneg (mul_nonneg (by norm_num) (A0_pos hz (by linarith only [hz']) _).le)
      (B0_pos hz hz' _).le
  have hle := (sq_le_sq₀ hp (mul_nonneg (by norm_num : (0:ℝ) ≤ 21/10) hab.le)).mp hh
  unfold s26Mass
  apply (div_le_iff₀ hab).2
  exact (totalLength_le_at hz hz' (7/25)).trans hle

end
end Bellman.RightPilot.Arc25
