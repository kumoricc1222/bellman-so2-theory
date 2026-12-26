import Bellman.RightPilot.Arc25.Balance
import Bellman.RightPilot.Arc25.Harmonic

open Set Bellman.SO2
open scoped ENNReal
namespace Bellman.RightPilot.Arc25
noncomputable section

def direction (v : ℂ) : ℂ := ‖v‖⁻¹ • v

theorem direction_dot (v : ℂ) : dot (direction v) v = ‖v‖ := by
  rw [direction,smul_dot,dot_self,pow_two]
  by_cases h : ‖v‖ = 0
  · simp [h]
  · exact inv_mul_cancel_left₀ h _

private theorem projection (δ : ℝ) (v : ℂ) (h : dot (n δ) v = 0)
    (k : 0 ≤ dot (u δ) v) : ‖v‖ = dot (u δ) v := by
  have e : dot (u δ) (u δ) = 1 := by rw [dot_self,u,norm_cis,one_pow]
  have i : dot (u δ) v ^ 2 + dot (n δ) v ^ 2 = dot (u δ) (u δ) * dot v v := by
    simp only [dot,n,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im]
    ring
  rw [h,e,dot_self,one_mul] at i
  exact (sq_eq_sq₀ (norm_nonneg _) k).mp (by linarith only [i])

private theorem dot_arc (C : ℂ) (ρ δ : ℝ) :
    dot (u δ) (onArc C ρ δ) = dot (u δ) C ∧
    dot (n δ) (onArc C ρ δ) = dot (n δ) C + ρ := by
  have ht : dot (u δ) (n δ) = 0 := by
    simp only [dot,n,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im]
    ring
  have hn : ‖n δ‖ = 1 := by simp [n,u,norm_mul]
  simp only [onArc,dot_add,dot_smul,ht,mul_zero,add_zero,dot_self,hn,one_pow,mul_one,and_self]

theorem straight_lengths {z : ℝ} {P B C D : ℂ} {ρ r s : ℝ}
    (c : Contacts z P B C D ρ r s)
    (h₃ : 0 ≤ dot (u r) (C-B)) (h₄ : 0 ≤ dot (u s) (D-C)) :
    ‖onArc C ρ r - B‖ = dot (u r) (C-B) ∧ ‖D-onArc C ρ s‖ = dot (u s) (D-C) := by
  have i := c.touchB
  have j := c.touchD
  rw [dot_sub] at i j h₃ h₄
  constructor
  · rw [projection r, dot_sub, (dot_arc C ρ r).1,dot_sub]
    · rw [dot_sub,(dot_arc C ρ r).2]; linarith only [i]
    · rw [dot_sub,(dot_arc C ρ r).1]; exact h₃
  · rw [projection s, dot_sub, (dot_arc C ρ s).1,dot_sub]
    · rw [dot_sub,(dot_arc C ρ s).2]; linarith only [j]
    · rw [dot_sub,(dot_arc C ρ s).1]; exact h₄

theorem length_pairing {a b t : ℝ} {P B C D u₁ u₂ ur us : ℂ}
    (h₁ : dot (j a b) B = -1) (h₂ : dot (vq a b) B + dot (qa a b) P = -1)
    (hC : C = P + (t:ℂ) * Complex.I * (D-P)) (hD : D.re = 0)
    (hd : us.im = t*(ur.re-us.re))
    (hp : rp a b t u₁ u₂ ur us = 0) (hb : rb a b t u₁ u₂ ur us = 0) :
    dot u₁ P + dot u₂ (B-P) + dot ur (C-B) + dot us (D-C) =
      weight a b t u₁ ur us + nu b u₁ := by
  have e : dot (ur-us) C + dot us D = dot (turn t (ur-us)) P := by
    rw [hC]
    simp only [dot,turn,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,hD,hd]
    ring
  have p := congrArg (fun v => dot v P) hp
  have q := congrArg (fun v => dot v B) hb
  have h0 (x : ℂ) : dot 0 x = 0 := by simp [dot]
  simp only [rp,rb,add_dot,sub_dot,← Complex.real_smul,smul_dot,h0,h₁] at p q
  rw [sub_dot] at e
  rw [dot_sub,dot_sub,dot_sub]
  linear_combination p + q + e - weight a b t u₁ ur us * h₂

def mass (z : ℝ) (P : ℂ) (r s : ℝ) :=
  weight (legA z) (legB z) (legB z / legA z) (direction P) (u r) (u s) +
    nu (legB z) (direction P) + (1 / legA z)*(r-s)

def stationary (z : ℝ) (P B : ℂ) (r s : ℝ) : Prop :=
  direction P - direction (B-P) + mt (legA z) (legB z) (direction (B-P)-u r) +
    turn (legB z / legA z) (u r-u s) = 0

theorem len_eq_mass {z : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) {P B C D : ℂ} {ρ r s : ℝ}
    (c : Contacts z P B C D ρ r s)
    (h₃ : 0 ≤ dot (u r) (C-B)) (h₄ : 0 ≤ dot (u s) (D-C))
    (hd : (u s).im = (legB z / legA z)*((u r).re-(u s).re))
    (hs : stationary z P B r s) : len P B C D ρ r s = mass z P r s := by
  have h1 : z ≤ 1 := by linarith only [hz.2]
  have hg : 0 < legA z^2-legB z^2 := by
    rw [legA_sq h1,legB_sq hz.1.le]; linarith only [hz.2]
  obtain ⟨hp,hb⟩ := balance (legB_pos hz.1).ne' (legs_sq hz.1.le h1) hg _ _ _ _ hd hs
  have i : dot (j (legA z) (legB z)) B = -1 := by
    simp only [dot,j]; linarith only [c.first]
  have k : dot (vq (legA z) (legB z)) B + dot (qa (legA z) (legB z)) P = -1 := by
    simp only [dot,vq,qa]; linarith only [c.second]
  have e := length_pairing i k c.center c.vertical hd hp hb
  obtain ⟨i₃,i₄⟩ := straight_lengths c h₃ h₄
  rw [direction_dot,direction_dot] at e
  rw [len,i₃,i₄,c.radius,mass]
  linarith only [e]

end
end Bellman.RightPilot.Arc25
