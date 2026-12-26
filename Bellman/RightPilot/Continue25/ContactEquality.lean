import Bellman.RightPilot.Continue25.ContactEvent

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25.Contact
open Arc25 Arc25.Atlas Arc25.Gap
noncomputable section

def endForce (z : ℝ) := qProfile (P z) (t z) (r z) (s z)
def distanceP (z : ℝ) :=
  Real.sqrt (selected z 0 * selected z 0 + selected z 1 * selected z 1)

open private selected_pneg from Bellman.RightPilot.Arc25.GlobalContinuity in
theorem distance_pos {z : ℝ} (hz : z ∈ band) : 0 < distanceP z := by
  have hp := selected_pneg (z := z) ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  apply Real.sqrt_pos.mpr
  exact add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg hp hp) (mul_self_nonneg _)

private theorem expansion {p q L s U : ℝ} (hl : 0 < L) (hL : L^2 = p*p+q*q) :
    L*((L⁻¹*p+s*U)^2 + (L⁻¹*q + -s)^2 - 1) =
      s*(2*(p*U-q)+L*s*(U*U+1)) := by
  have hu : (L⁻¹*p)^2 + (L⁻¹*q)^2 = 1 := by
    rw [mul_pow,mul_pow,← mul_add,inv_pow,pow_two p,pow_two q,← hL]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hl.ne')
  calc
    _ = L*((L⁻¹*p)^2 + (L⁻¹*q)^2 - 1) +
        s*(L*L⁻¹*2*(p*U-q)+L*s*(U*U+1)) := by ring
    _ = _ := by rw [hu,mul_inv_cancel₀ hl.ne']; ring

private theorem angle_bounds {z : ℝ} (hz : z ∈ band) : 0 < r z ∧ r z ≤ 1 := by
  have rr := radius21 (z := z) (by linarith only [hz.1]) (by linarith only [hz.2])
  unfold gamma25 at rr
  constructor <;> linarith only [rr.1,rr.2]

open private turn_factor from Bellman.RightPilot.Continue25.Terminal in
theorem norm_balance {z : ℝ} (hz : z ∈ band) :
    distanceP z * (‖endForce z‖^2-1) = Real.sin (r z) * balance z := by
  have ht : z ∈ Ioo (0:ℝ) (1/2) := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have ha := legA_pos (show z < 1 by linarith only [ht.2])
  have hr : r z ∈ Icc (0:ℝ) 1 := ⟨(angle_bounds hz).1.le,(angle_bounds hz).2⟩
  have he : (height z (r z))^2 - (legA z * Real.cos (r z))^2 = (Real.sin (r z))^2 := by
    have hc := mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (r z)) ht.1.le
    rw [height,Real.sq_sqrt (by linarith only [hc,ht.2]),mul_pow,
      legA_sq (by linarith only [ht.2])]
    nlinarith only [Real.sin_sq_add_cos_sq (r z)]
  have hL : distanceP z ^ 2 = selected z 0 * selected z 0 + selected z 1 * selected z 1 :=
    Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have hd : 0 < legA z * (legA z * Real.cos (r z) + height z (r z)) :=
    positive_denominator hz
  rw [endForce,qProfile,t,s, turning ht hr,turn_factor ha hd he,Complex.sq_norm,Complex.normSq_apply]
  simp only [direction,P,pointP,Complex.add_re,Complex.add_im,Complex.smul_re,
    Complex.smul_im,smul_eq_mul,Complex.norm_def,Complex.normSq_apply]
  simpa only [pow_two, distanceP, balance, defect, r] using
    (expansion (s := Real.sin (r z))
      (U := tangent (legA z) (legB z) (Real.cos (r z)) (Real.sin (r z)) (height z (r z)))
      (distance_pos hz) hL)

theorem disk_iff {z : ℝ} (hz : z ∈ band) : ‖endForce z‖ ≤ 1 ↔ threshold ≤ z := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (angle_bounds hz).1
    (by linarith only [(angle_bounds hz).2,Real.pi_gt_three])
  have hd := distance_pos hz
  have he := norm_balance hz
  rw [← sign_iff hz]
  constructor
  · intro h
    have hl : ‖endForce z‖^2-1 ≤ 0 := by nlinarith only [h,norm_nonneg (endForce z)]
    by_contra! hb
    have hq := mul_nonpos_of_nonneg_of_nonpos hd.le hl
    rw [he] at hq
    exact (not_lt_of_ge hq) (mul_pos hs hb)
  · intro hb
    have h := mul_nonpos_of_nonneg_of_nonpos hs.le hb
    rw [← he] at h
    by_contra! hf
    exact (not_lt_of_ge h) (mul_pos hd (by nlinarith only [hf]))

theorem force_at_threshold : ‖endForce threshold‖ = 1 := by
  have hz : threshold ∈ band := Ioo_subset_Icc_self threshold_spec.1
  have h := norm_balance hz
  rw [threshold_spec.2,mul_zero] at h
  have he := (mul_eq_zero.mp h).resolve_left (distance_pos hz).ne'
  nlinarith only [he,norm_nonneg (endForce threshold)]

end
end Bellman.RightPilot.Continue25.Contact
