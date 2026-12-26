import Bellman.RightPilot.Arc25.Witness
import Bellman.SO2.S28.Support
import Mathlib.Data.Real.Pi.Bounds

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

theorem score_harmonic (z δ : ℝ) (X Y H : ℂ) :
    score z δ X Y H =
      (legB z * (X-H).re - legA z * (Y-H).im) * Real.cos δ +
      (-legB z * (X-H).im - legA z * (Y-H).re) * Real.sin δ := by
  simp only [score,dot,u,n,cis_re,cis_im,Real.cos_neg,Real.sin_neg,
    Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
  ring

theorem segment {z l r δ : ℝ} {W : Set ℂ} {X Y H : ℂ}
    (x : X ∈ W) (y : Y ∈ W) (h : H ∈ W)
    (a : 1 ≤ score z l X Y H) (b : 1 ≤ score z r X Y H)
    (d : r-l < Real.pi) (hl : l ≤ δ) (hr : δ ≤ r) : Covers z W δ := by
  refine ⟨X,x,Y,y,H,h,?_⟩
  rw [score_harmonic] at a b ⊢
  exact harmonic_lower zero_le_one ⟨hl,hr⟩ d a b

theorem full_turn {z : ℝ} {W : Set ℂ}
    (h : ∀ δ ∈ Icc (-(Real.pi/2)) (3*Real.pi/2), Covers z W δ) :
    ∀ δ, Covers z W δ := by
  intro δ
  obtain ⟨t,ht,he⟩ := Complex.norm_eq_one_iff'.mp (norm_cis (-δ))
  change cis t = u δ at he
  suffices ∃ x ∈ Icc (-(Real.pi/2)) (3*Real.pi/2), u x = u δ by
    obtain ⟨x,hx,eq⟩ := this
    simpa only [Covers,score,n,eq] using h x hx
  rcases le_total t (Real.pi/2) with h₁ | h₁
  · exact ⟨-t,⟨by linarith,by linarith [ht.1,Real.pi_pos]⟩,by rw [u,neg_neg]; exact he⟩
  · refine ⟨2*Real.pi-t,⟨by linarith [ht.2,Real.pi_pos],by linarith⟩,?_⟩
    rw [u,show -(2*Real.pi-t) = t-2*Real.pi by ring,cis_periodic.sub_eq]
    exact he

def seam (z : ℝ) := Real.pi/2 + S28.theta z

/-- Contact equations for the two atoms and the two tangencies.
The continuously moving contact is encoded by the center formula. -/
structure Contacts (z : ℝ) (P B C D : ℂ) (ρ r s : ℝ) : Prop where
  vertical : D.re = 0
  first : -legA z * B.re - legB z * B.im = 1
  second : legB z * (-legB z * B.re - legA z * B.im) +
    legA z * (-legA z * P.re + legB z * P.im) = 1
  center : C = P + ((legB z / legA z : ℝ) : ℂ) * Complex.I * (D-P)
  radius : ρ = 1/legA z
  touchB : dot (n r) (B-C) = ρ
  touchD : dot (n s) (D-C) = ρ

variable {z : ℝ} {P B C D : ℂ} {ρ r s : ℝ}

theorem Contacts.touch (c : Contacts z P B C D ρ r s) (hz : z < 1)
    {δ : ℝ} {Y : ℂ} (hy : dot (n δ) (Y-C) = ρ) : score z δ D Y P = 1 := by
  have hn : dot (n δ) (n δ) = 1 := by
    have hm : ‖n δ‖ = 1 := by simp [n,u,norm_mul]
    rw [dot_eq_re,mul_comm,unit_mul_conj hm,Complex.one_re]
  have e : score z δ D (onArc C ρ δ) P = 1 := by
    rw [c.center,c.radius]; exact arc_score hz P D δ
  rw [score,onArc,dot_sub,dot_sub,dot_add,dot_smul,hn] at e
  rw [score,dot_sub,dot_sub]
  rw [dot_sub] at hy
  rw [show dot (n δ) Y = dot (n δ) C + ρ by linarith only [hy]]
  simpa only [mul_one] using e

theorem Contacts.closure (c : Contacts z P B C D ρ r s) :
    score z (-(Real.pi/2)) 0 D B = 1 ∧ score z (3*Real.pi/2) 0 0 B = 1 := by
  have eq : u (3*Real.pi/2) = u (-(Real.pi/2)) := by
    rw [u,u,neg_neg,show -(3*Real.pi/2) = Real.pi/2-2*Real.pi by ring,cis_periodic.sub_eq]
  simp only [score,n,eq]
  constructor <;> simp [u,dot,Complex.mul_re,Complex.mul_im,c.vertical] <;>
    linarith only [c.first]

theorem Contacts.other (c : Contacts z P B C D ρ r s) (hz : z ∈ Ioo (0:ℝ) 1) :
    score z (seam z) B P 0 = 1 ∧ score z (seam z) B P D = 1 := by
  have ha : Real.cos (seam z) = -legB z := by
    simp [seam,Real.cos_add,S28.theta_sin hz]
  have hb : Real.sin (seam z) = legA z := by
    simp [seam,Real.sin_add,S28.theta_cos hz]
  constructor <;> rw [score_harmonic,ha,hb] <;>
    simp only [sub_zero,Complex.sub_re,Complex.sub_im,c.vertical] <;>
    linarith only [c.second]

end
end Bellman.RightPilot.Arc25
