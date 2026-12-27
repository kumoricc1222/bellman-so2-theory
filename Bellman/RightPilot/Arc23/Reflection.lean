import Bellman.RightPilot.Arc24.Unit
import Bellman.RightPilot.Arc25.Balance
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

open Set Bellman.SO2 Bellman.RightPilot.Arc25
namespace Bellman.RightPilot.Arc23.Reflection
noncomputable section

/-- Reflection across the line perpendicular to g when g is unit. -/
def refl (g x : ℂ) : ℂ := x - (2 * dot x g) • g

theorem refl_adjoint (g x y : ℂ) : dot (refl g x) y = dot x (refl g y) := by
  simp only [refl, sub_dot, dot_sub, smul_dot, dot_smul]
  rw [dot_comm g y]
  ring

theorem refl_self (g x : ℂ) (hg : dot g g = 1) :
    dot (refl g x) (refl g x) = dot x x := by
  simp only [refl, sub_dot, dot_sub, smul_dot, dot_smul, hg]
  rw [dot_comm g x]
  ring

theorem refl_twice (g x : ℂ) (hg : dot g g = 1) : refl g (refl g x) = x := by
  unfold refl
  rw [sub_dot, smul_dot, hg]
  module

theorem unit_iff (x : ℂ) : dot x x = 1 ↔ ‖x‖ = 1 := by
  rw [dot_self]
  constructor
  · intro h
    nlinarith only [h, norm_nonneg x]
  · intro h
    rw [h]
    norm_num

theorem norm_refl (g x : ℂ) (hg : ‖g‖ = 1) : ‖refl g x‖ = ‖x‖ := by
  have h := refl_self g x ((unit_iff g).mpr hg)
  rw [dot_self, dot_self] at h
  nlinarith only [h, norm_nonneg (refl g x), norm_nonneg x]

def v (a b : ℝ) : ℂ := ⟨b,a⟩
def j (a b : ℝ) : ℂ := ⟨a,b⟩
def q (a b : ℝ) : ℂ := ⟨a,-b⟩
def nt (a b : ℝ) : ℂ := ⟨-b,a⟩

def aa (a b : ℝ) := 2*a*b*(1-2*b^2)*(1-4*b^2)
def bb (b : ℝ) := 1-6*b^2+20*b^4-16*b^6
def ur (a b : ℝ) : ℂ :=
  ⟨bb b / Real.sqrt (aa a b ^ 2 + bb b ^ 2),
   -aa a b / Real.sqrt (aa a b ^ 2 + bb b ^ 2)⟩

private theorem v_unit {a b : ℝ} (h : a^2+b^2=1) : dot (v a b) (v a b) = 1 := by
  change b*b+a*a=1
  nlinarith only [h]
private theorem j_unit {a b : ℝ} (h : a^2+b^2=1) : dot (j a b) (j a b) = 1 := by
  change a*a+b*b=1
  nlinarith only [h]
private theorem q_unit {a b : ℝ} (h : a^2+b^2=1) : dot (q a b) (q a b) = 1 := by
  change a*a+(-b)*(-b)=1
  nlinarith only [h]

/-- The polynomial reflection identity that fixes the ray of u_r. -/
theorem reflection_identity {a b : ℝ} (hab : a^2+b^2=1) :
    b • refl (v a b) (refl (j a b) (q a b)) - a • v a b =
      (⟨-aa a b, -bb b⟩ : ℂ) := by
  have hqv : dot (q a b) (v a b) = 0 := by
    change a*b+(-b)*a=0
    ring
  have hjv : dot (j a b) (v a b) = 2*a*b := by
    change a*b+b*a=_
    ring
  have hqj : dot (q a b) (j a b) = a^2-b^2 := by
    change a*a+(-b)*b=_
    ring
  have h : refl (v a b) (refl (j a b) (q a b)) =
      q a b - (2*(a^2-b^2)) • j a b + (8*a*b*(a^2-b^2)) • v a b := by
    simp only [refl, sub_dot, smul_dot, hqv, hjv, hqj]
    module
  rw [h]
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
  · change b * (a - (2*(a^2-b^2))*a + (8*a*b*(a^2-b^2))*b) - a*b = -aa a b
    unfold aa
    linear_combination -2*a*b*(1-4*b^2) * hab
  · change b * (-b - (2*(a^2-b^2))*b + (8*a*b*(a^2-b^2))*a) - a*a = -bb b
    unfold bb
    linear_combination (-1 + 6*b^2 - 16*b^4 + 8*a^2*b^2) * hab

theorem ur_unit {a b : ℝ} (h : 0 < aa a b ^ 2 + bb b ^ 2) :
    dot (ur a b) (ur a b) = 1 := by
  have hs := Real.sq_sqrt h.le
  have hn : Real.sqrt (aa a b ^ 2 + bb b ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  change (bb b / _)*(bb b / _) + (-aa a b / _)*(-aa a b / _) = 1
  field_simp
  nlinarith only [hs]

theorem ray_nonzero {a b : ℝ} (ha : 0 < aa a b) :
    0 < aa a b ^ 2 + bb b ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg _)

/-- The reflected second and third jumps have the same prescribed weight. -/
theorem jump_ratio {a b : ℝ} (hab : a^2+b^2=1)
    (h : 0 < aa a b ^ 2 + bb b ^ 2) :
    b * dot (refl (j a b) (refl (v a b) (ur a b))) (q a b) =
      a * dot (ur a b) (v a b) := by
  have hz : dot (ur a b) (⟨-aa a b,-bb b⟩ : ℂ) = 0 := by
    change (bb b / _) * (-aa a b) + (-aa a b / _) * (-bb b) = 0
    ring
  rw [← reflection_identity hab, dot_sub, dot_smul, dot_smul] at hz
  rw [refl_adjoint, refl_adjoint]
  linarith only [hz]

def lam (a b : ℝ) := 2 * dot (ur a b) (v a b) / b
def p (a b : ℝ) := refl (v a b) (ur a b)
def nu (a b : ℝ) := 2 * dot (p a b) (j a b)
def u2 (a b : ℝ) := refl (j a b) (p a b)
def w (a b : ℝ) := refl (q a b) (u2 a b)

theorem force_jumps {a b : ℝ} (hab : a^2+b^2=1) (hb : b ≠ 0)
    (hd : 0 < aa a b ^ 2 + bb b ^ 2) :
    p a b = ur a b - (lam a b * b) • v a b ∧
    u2 a b = p a b - nu a b • j a b ∧
    w a b = u2 a b - (lam a b * a) • q a b := by
  have hl : lam a b * b = 2 * dot (ur a b) (v a b) := by
    unfold lam
    field_simp
  have hq : lam a b * a = 2 * dot (u2 a b) (q a b) := by
    have hr := jump_ratio hab hd
    change b * dot (u2 a b) (q a b) = a * dot (ur a b) (v a b) at hr
    unfold lam
    field_simp
    nlinarith only [hr]
  exact ⟨by rw [hl]; rfl, rfl, by rw [hq]; rfl⟩

theorem force_units {a b : ℝ} (hab : a^2+b^2=1)
    (hd : 0 < aa a b ^ 2 + bb b ^ 2) :
    dot (ur a b) (ur a b) = 1 ∧ dot (p a b) (p a b) = 1 ∧
    dot (u2 a b) (u2 a b) = 1 ∧ dot (w a b) (w a b) = 1 := by
  have h0 := ur_unit hd
  have h1 : dot (p a b) (p a b) = 1 := (refl_self _ _ (v_unit hab)).trans h0
  have h2 : dot (u2 a b) (u2 a b) = 1 := (refl_self _ _ (j_unit hab)).trans h1
  exact ⟨h0,h1,h2,(refl_self _ _ (q_unit hab)).trans h2⟩

def eta (b : ℝ) (n : ℝ) := Real.sqrt (1-b^2*n^2)
def u1 (b n : ℝ) : ℂ := ⟨-eta b n,-b*n⟩

theorem u1_unit {b n : ℝ} (h : 0 ≤ 1-b^2*n^2) :
    dot (u1 b n) (u1 b n) = 1 := by
  have hs := Real.sq_sqrt h
  change (-eta b n)*(-eta b n) + (-b*n)*(-b*n) = 1
  unfold eta
  nlinarith only [hs]

def cs (a b : ℝ) :=
  a^2 * lam a b - a*b*(ur a b).im + b^2*(ur a b).re -
    a^2*eta b (nu a b) + a^3*nu a b
def ss (a b : ℝ) := Real.sqrt (1-(cs a b)^2)
def us (a b : ℝ) : ℂ := ⟨cs a b,-ss a b⟩
def mu (a b : ℝ) := (ss a b + b/a*((ur a b).re-cs a b))/a
def kappa (a b : ℝ) := cs a b + b/a*((ur a b).im + ss a b)
def n0 (a b : ℝ) := u1 b (nu a b) + turn (b/a) (ur a b - us a b)
def dn (a b : ℝ) := 2 * dot (w a b) (nt a b) + mu a b

theorem us_unit {a b : ℝ} (h : 0 ≤ 1-(cs a b)^2) :
    dot (us a b) (us a b) = 1 := by
  have hs := Real.sq_sqrt h
  change cs a b * cs a b + (-ss a b)*(-ss a b) = 1
  unfold ss
  nlinarith only [hs]

/-- Exact norm factorization given the vector balance. -/
theorem n0_factor {a b : ℝ} (hab : a^2+b^2=1)
    (h : n0 a b = w a b + mu a b • nt a b)
    (hw : dot (w a b) (w a b) = 1) :
    dot (n0 a b) (n0 a b) - 1 = mu a b * dn a b := by
  have hn : dot (nt a b) (nt a b) = 1 := by
    change (-b)*(-b)+a*a=1
    nlinarith only [hab]
  rw [h]
  simp only [add_dot, dot_add, smul_dot, dot_smul, hw, hn]
  rw [dot_comm (nt a b) (w a b)]
  unfold dn
  ring


def d (a b : ℝ) := Real.sqrt (aa a b ^ 2 + bb b ^ 2)

theorem d_sq {a b : ℝ} (hab : a^2+b^2=1) :
    d a b ^ 2 = 1-8*b^2+24*b^4-16*b^6 := by
  have he := Real.sq_sqrt (add_nonneg (sq_nonneg (aa a b)) (sq_nonneg (bb b)))
  change d a b ^ 2 = _ at he
  rw [he]
  unfold aa bb
  linear_combination (4*b^2*(1-2*b^2)^2*(1-4*b^2)^2) * hab

theorem d_ur_re {a b : ℝ} (hd : 0 < aa a b ^ 2 + bb b ^ 2) :
    d a b * (ur a b).re = bb b := by
  have hn : d a b ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hd)
  change d a b * (bb b / d a b) = bb b
  field_simp

theorem d_ur_im {a b : ℝ} (hd : 0 < aa a b ^ 2 + bb b ^ 2) :
    d a b * (ur a b).im = -aa a b := by
  have hn : d a b ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hd)
  change d a b * (-aa a b / d a b) = -aa a b
  field_simp
  ring

theorem d_lam {a b : ℝ} (hab : a^2+b^2=1) (hb : b ≠ 0)
    (hd : 0 < aa a b ^ 2 + bb b ^ 2) :
    d a b * lam a b = -2*(8*b^4-8*b^2+1) := by
  calc
    d a b * lam a b = 2*((d a b*(ur a b).re)*b + (d a b*(ur a b).im)*a)/b := by
      unfold lam dot v
      change _ = _
      ring
    _ = _ := by
      rw [d_ur_re hd, d_ur_im hd]
      unfold aa bb
      field_simp [hb]
      linear_combination (-4*b*(1-2*b^2)*(1-4*b^2)) * hab

private theorem p_eq {a b : ℝ} (hb : b ≠ 0) :
    p a b = ur a b - (lam a b*b) • v a b := by
  have he : lam a b * b = 2 * dot (ur a b) (v a b) := by
    unfold lam
    field_simp
  rw [he]
  rfl

theorem d_nu {a b : ℝ} (hab : a^2+b^2=1) (hb : b ≠ 0)
    (hd : 0 < aa a b ^ 2 + bb b ^ 2) :
    d a b * nu a b = a*(2-8*b^2) := by
  have he : dot (v a b) (j a b) = 2*a*b := by
    change b*a+a*b=_
    ring
  have hh : d a b * nu a b =
      2*(bb b*a-aa a b*b)-4*a*b^2*(d a b*lam a b) := by
    unfold nu
    rw [p_eq hb, sub_dot, smul_dot, he]
    have hdot : dot (ur a b) (j a b) = (ur a b).re*a + (ur a b).im*b := rfl
    rw [hdot]
    linear_combination 2*a*(d_ur_re hd) + 2*b*(d_ur_im hd)
  rw [hh, d_lam hab hb hd]
  unfold aa bb
  ring

private theorem w_eq {a b : ℝ} (hab : a^2+b^2=1) (hb : b ≠ 0)
    (hd : 0 < aa a b ^ 2 + bb b ^ 2) :
    w a b = ur a b - (lam a b) • (⟨1,0⟩ : ℂ) - (nu a b) • j a b := by
  obtain ⟨hp,hu,hw⟩ := force_jumps hab hb hd
  rw [hw, hu, hp]
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  · change (ur a b).re - lam a b*b*b - nu a b*a - (lam a b*a)*a =
      (ur a b).re - lam a b*1 - nu a b*a
    linear_combination -lam a b * hab
  · change (ur a b).im - lam a b*b*a - nu a b*b - (lam a b*a)*(-b) =
      (ur a b).im - lam a b*0 - nu a b*b
    ring

theorem d_dot_w_nt {a b : ℝ} (hab : a^2+b^2=1) (hb : b ≠ 0)
    (hd : 0 < aa a b ^ 2 + bb b ^ 2) :
    d a b * dot (w a b) (nt a b) =
      b*(32*b^6-64*b^4+36*b^2-5) := by
  rw [w_eq hab hb hd]
  have hh : dot (ur a b - (lam a b) • (⟨1,0⟩ : ℂ) -
      (nu a b) • j a b) (nt a b) =
      -b*(ur a b).re+a*(ur a b).im+b*lam a b := by
    simp only [sub_dot, smul_dot]
    change ((ur a b).re*(-b)+(ur a b).im*a) -
      lam a b*(1*(-b)+0*a) - nu a b*(a*(-b)+b*a) = _
    ring
  rw [hh]
  have h1 := d_ur_re hd
  have h2 := d_ur_im hd
  have h3 := d_lam hab hb hd
  simp only [aa, bb] at h1 h2
  linear_combination -b*h1 + a*h2 + b*h3 -
    (2*b*(1-2*b^2)*(1-4*b^2)) * hab

end

theorem bb_pos {b : ℝ} (hb : 0 < b) (hb2 : b^2 ≤ 1/2) : 0 < bb b := by
  have he : bb b = (1-2*b^2)^3 + 8*b^4*(1-b^2) := by
    unfold bb
    ring
  rw [he]
  have h : 0 ≤ (1-2*b^2)^3 := pow_nonneg (by linarith) _
  have h' : 0 < 8*b^4*(1-b^2) := mul_pos (by positivity) (by linarith)
  linarith

theorem ray_exists {a b : ℝ} (hb : 0 < b) (hb2 : b^2 ≤ 1/2) :
    0 < aa a b ^ 2 + bb b ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (bb_pos hb hb2))

theorem ur_quadrant {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hb2 : b^2 < 1/4) :
    0 < (ur a b).re ∧ (ur a b).im < 0 := by
  have ha' : 0 < aa a b := by
    unfold aa
    exact mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  have hb' := bb_pos hb (show b^2 ≤ 1/2 by linarith)
  have hd := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha') (sq_nonneg (bb b)))
  exact ⟨div_pos hb' hd, div_neg_of_neg_of_pos (neg_neg_of_pos ha') hd⟩

private theorem mu_mul {a b : ℝ} (ha : a ≠ 0) :
    mu a b * a = ss a b + b/a*((ur a b).re-cs a b) := by
  unfold mu
  field_simp [ha] <;> ring

theorem lambda_balance {a b : ℝ} (hab : a^2+b^2=1) (ha : a ≠ 0) :
    lam a b + a*nu a b + mu a b*b = eta b (nu a b) + kappa a b := by
  have he : a^2 * (lam a b + a*nu a b + mu a b*b - eta b (nu a b) - kappa a b) = 0 := by
    calc
      _ = (a^2*lam a b + a^3*nu a b - a^2*eta b (nu a b) +
          b^2*(ur a b).re - a*b*(ur a b).im) - (a^2+b^2)*cs a b := by
            unfold mu kappa
            field_simp [ha]
            ring
      _ = 0 := by rw [hab, one_mul]; unfold cs; ring
  have hz := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 ha)
  linarith

/-- The balanced third atom and the two endpoint force identities. -/
theorem n0_eq {a b : ℝ} (hab : a^2+b^2=1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : 0 < aa a b ^ 2 + bb b ^ 2) :
    n0 a b = w a b + mu a b • nt a b := by
  have hl := lambda_balance (b := b) hab ha
  have hm := mu_mul (b := b) ha
  rw [w_eq hab hb hd]
  apply Complex.ext <;>
    simp only [n0, u1, turn, us, nt, j, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.smul_re, Complex.smul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, smul_eq_mul, mul_zero, zero_mul, mul_one, one_mul,
      zero_add, add_zero, sub_zero]
  · unfold kappa at hl
    linear_combination hl
  · linear_combination -hm
end Bellman.RightPilot.Arc23.Reflection
