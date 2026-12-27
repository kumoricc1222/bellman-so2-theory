import Bellman.RightPilot.Arc24.Straight
import Bellman.RightPilot.Arc24.Jumps

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24
open Arc25 Frame Segments
noncomputable section

/-- Work identity with two distinct contact points P and Q. The moving
contact is at P, while the second atomic equation uses Q. -/
theorem pairing {a b t L N : ℝ} {P Q B C D u₁ w u₂ ur us : ℂ}
    (hi : dot (j a b) B = -1) (hk : dot (vq a b) B + dot (qa a b) Q = -1)
    (hC : C = P + (t:ℂ)*Complex.I*(D-P)) (hD : D.re = 0)
    (hd : us.im = t*(ur.re-us.re)) (hp : w = u₁ + turn t (ur-us))
    (hq : w-u₂ = -((L:ℂ)*qa a b))
    (hb : u₂-ur = -((L:ℂ)*vq a b) - (N:ℂ)*j a b) :
    dot u₁ P + dot w (Q-P) + dot u₂ (B-Q) +
      dot ur (C-B) + dot us (D-C) = L + N := by
  have e : dot (ur-us) C + dot us D = dot (turn t (ur-us)) P := by
    rw [hC]
    simp only [dot,turn,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,hD,hd]
    ring
  have p := congrArg (fun v => dot v P) hp
  have q := congrArg (fun v => dot v Q) hq
  have k := congrArg (fun v => dot v B) hb
  simp only [add_dot,sub_dot,neg_dot,← Complex.real_smul,smul_dot] at p q k e
  simp only [dot_sub]
  linear_combination -p + q + k + e - L*hk - N*hi

private theorem step_work {v : ℝ} {X : ℂ} (hu : ‖X‖ = 1) :
    dot X (v • X) = v := by rw [dot_smul,dot_self,hu,one_pow,mul_one]

set_option maxHeartbeats 1400000 in
theorem signed_sum {z χ r v h ℓ d : ℝ}
    (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1)
    (hun : ‖U χ‖ = 1 ∧ ‖W z χ r‖ = 1 ∧ ‖V z χ r‖ = 1)
    (hc : contacts z χ r (v,h,ℓ) d) :
    v + h + ℓ + tailR z χ r v h ℓ + tailS z χ r v = price z χ r + atom z χ := by
  let P := v • U χ
  let Q := P + h • W z χ r
  let B := Q + ℓ • V z χ r
  let D : ℂ := ⟨0,d⟩
  let C := C₀ z r + v • C₁ z r (U χ)
  have hd : d = d₀ z r + v*d₁ z r (U χ) := ((contacts_iff hz hr).mp hc).2
  have hC : C = P + ((legB z/legA z:ℝ):ℂ)*Complex.I*(D-P) := by
    have hp : pointP (v*(U χ).re) (v*(U χ).im) = P := by
      apply Complex.ext <;> simp only [P,pointP,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    unfold C D
    rw [← center_eq hz hr,pointC,pointD_eq hz hr,hp,hd]
  have hi : dot (j (legA z) (legB z)) B = -1 := by
    have hi : -legA z * B.re - legB z * B.im = 1 := hc.1.1
    simp only [dot,j]
    linarith only [hi]
  have hk : dot (vq (legA z) (legB z)) B + dot (qa (legA z) (legB z)) Q = -1 := by
    have hk : legB z * (-legB z * B.re - legA z * B.im) +
      legA z * (-legA z * Q.re + legB z * Q.im) = 1 := hc.1.2
    simp only [dot,vq,qa]
    linarith only [hk]
  obtain ⟨hw,hb⟩ := Frame.jumps (χ := χ) hz hr
  have hh := pairing (u₁ := U χ) (w := W z χ r) (u₂ := V z χ r)
    hi hk hC (by rfl) (endpoint_equation hz hr) rfl hw hb
  have h₁ : dot (U χ) P = v := step_work hun.1
  have h₂ : dot (W z χ r) (Q-P) = h := by
    rw [show Q - P = h • W z χ r from add_sub_cancel_left _ _]
    exact step_work hun.2.1
  have h₃ : dot (V z χ r) (B-Q) = ℓ := by
    rw [show B - Q = ℓ • V z χ r from add_sub_cancel_left _ _]
    exact step_work hun.2.2
  have h₄ : dot (u r) (C-B) = tailR z χ r v h ℓ := by
    change dot (u r) (C-B) = 0 - dot (B-C) (u r)
    rw [zero_sub, dot_comm (B-C), ← dot_neg, neg_sub]
  have h₅ : dot (u (endAngle z r)) (D-C) = tailS z χ r v := by
    rw [dot_comm]
    unfold D
    rw [hd]
    rfl
  rw [h₁,h₂,h₃,h₄,h₅] at hh
  exact hh

end
end Bellman.RightPilot.Arc24
