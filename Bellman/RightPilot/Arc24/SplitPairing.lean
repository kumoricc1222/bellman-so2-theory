import Bellman.RightPilot.Arc24.Pairing

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.SplitPairing
open Arc25
noncomputable section

/-- The two separated atomic contacts use BJ and Bq, respectively.
The center remains tied to P. All displacements here are oriented. -/
theorem pairing {a b t L N k : ℝ} {P Q BJ Bq C D u₁ w u₂ p ur us g : ℂ}
    (hi : dot (j a b) BJ = -1)
    (hk : dot (vq a b) Bq + dot (qa a b) Q = -1)
    (hC : C = P + (t:ℂ)*Complex.I*(D-P)) (hD : D.re = 0)
    (hd : us.im = t*(ur.re-us.re)) (hp : w = u₁ + turn t (ur-us))
    (hq : w-u₂ = -((L:ℂ)*qa a b))
    (hj : u₂-p = -((N:ℂ)*j a b))
    (hb : p-ur = -((L:ℂ)*vq a b))
    (hg : Bq-BJ = k • g) (hpg : dot p g = ‖p‖) :
    dot u₁ P + dot w (Q-P) + dot u₂ (BJ-Q) + dot ur (C-Bq) +
      dot us (D-C) + k*‖p‖ = L + N := by
  have e : dot (ur-us) C + dot us D = dot (turn t (ur-us)) P := by
    rw [hC]
    simp only [dot,turn,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,hD,hd]
    ring
  have f := congrArg (fun v => dot v P) hp
  have q := congrArg (fun v => dot v Q) hq
  have j' := congrArg (fun v => dot v BJ) hj
  have b' := congrArg (fun v => dot v Bq) hb
  have g' : dot p (Bq-BJ) = k*‖p‖ := by rw [hg,dot_smul,hpg]
  simp only [add_dot,sub_dot,neg_dot,← Complex.real_smul,smul_dot] at f q j' b' e
  simp only [dot_sub] at g' ⊢
  linear_combination -f + q + j' + b' + e - g' - L*hk - N*hi

/-- The signed work outside the split segment is L+N-k‖p‖.
For a unit displacement direction and nonnegative k this gives the
actual length change, provided the other pieces follow their directions. -/
theorem length_difference {A k M : ℝ} {p g : ℂ}
    (hk : 0 ≤ k) (hg : ‖g‖ = 1) (hpg : dot p g = ‖p‖)
    (h : A + dot p (k • g) = M) :
    A + ‖k • g‖ - M = k*(1-‖p‖) := by
  rw [dot_smul,hpg] at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk, hg, mul_one]
  linarith only [h]

theorem equal_length_of_zero {A M : ℝ} (h : A = M) :
    A + (0:ℝ) = M := by simpa using h

theorem equal_length_of_unit {A k M : ℝ} {p : ℂ}
    (hp : ‖p‖ = 1) (h : A + k*‖p‖ = M) : A + k = M := by
  simpa only [hp,mul_one] using h

end
end Bellman.RightPilot.Arc24.SplitPairing

