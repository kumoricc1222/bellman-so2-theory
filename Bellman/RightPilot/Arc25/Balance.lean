import Bellman.SO2.Model

/-! S25 §3. Algebraic balance in the orthonormal `(N,X₀)` frame. -/

open Bellman.SO2
namespace Bellman.RightPilot.Arc25

noncomputable def turn (t : ℝ) (w : ℂ) : ℂ := w + (t : ℂ) * Complex.I * w
def j (a b : ℝ) : ℂ := ⟨a,b⟩
def vq (a b : ℝ) : ℂ := ⟨b^2,a*b⟩
def qa (a b : ℝ) : ℂ := ⟨a^2,-(a*b)⟩

/-- Transpose of the derivative of the contact map P ↦ B. -/
noncomputable def mt (a b : ℝ) (w : ℂ) : ℂ :=
  ⟨(a^2*w.re - (a^3/b)*w.im)/(a^2-b^2),
   (-(a*b)*w.re + a^2*w.im)/(a^2-b^2)⟩

noncomputable def eta (u : ℂ) : ℝ := -u.re
noncomputable def nu (b : ℝ) (u : ℂ) : ℝ := -u.im / b
noncomputable def kappa (t : ℝ) (ur us : ℂ) : ℝ := us.re + t*(ur.im-us.im)
noncomputable def weight (a b t : ℝ) (u1 ur us : ℂ) : ℝ :=
  kappa t ur us + eta u1 - a * nu b u1
noncomputable def rb (a b t : ℝ) (u1 u2 ur us : ℂ) : ℂ :=
  u2 - ur + (weight a b t u1 ur us : ℂ) * vq a b + (nu b u1 : ℂ) * j a b
noncomputable def rp (a b t : ℝ) (u1 u2 ur us : ℂ) : ℂ :=
  u1 - u2 + (weight a b t u1 ur us : ℂ) * qa a b + turn t (ur-us)

private theorem nu_mul {b : ℝ} (hb : b ≠ 0) (u : ℂ) : b * nu b u = -u.im := by
  unfold nu
  field_simp [hb] <;> ring

private theorem mt_add (a b : ℝ) (u v : ℂ) :
    mt a b (u+v) = mt a b u + mt a b v := by
  apply Complex.ext <;> simp [mt, Complex.add_re, Complex.add_im] <;> ring

private theorem mt_sub (a b : ℝ) (u v : ℂ) :
    mt a b (u-v) = mt a b u - mt a b v := by
  apply Complex.ext <;> simp [mt, Complex.sub_re, Complex.sub_im] <;> ring

private theorem mt_smul (a b l : ℝ) (u : ℂ) :
    mt a b ((l : ℂ)*u) = (l : ℂ)*mt a b u := by
  apply Complex.ext <;> simp [mt, Complex.mul_re, Complex.mul_im] <;> ring

private theorem mt_j {a b : ℝ} (hb : b ≠ 0) (a0 : a^2-b^2 ≠ 0) :
    mt a b (j a b) = 0 := by
  apply Complex.ext
  · simp [mt, j]
    field_simp [hb, a0] <;> ring
  · simp [mt, j, a0] <;> ring

private theorem mt_vq {a b : ℝ} (hb : b ≠ 0) (a0 : a^2-b^2 ≠ 0) :
    mt a b (vq a b) = -(qa a b) := by
  apply Complex.ext
  · simp [mt, vq, qa]
    field_simp
    ring
  · simp [mt, vq, qa]
    field_simp
    ring

/-- The matrix Mᵀ−I is nonsingular. -/
private theorem mt_fixed {a b : ℝ} (hb : b ≠ 0) (hab : a^2+b^2=1)
    (hg : 0 < a^2-b^2) {w : ℂ} (h : mt a b w = w) : w = 0 := by
  have hg0 : a^2-b^2 ≠ 0 := ne_of_gt hg
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  change (a^2*w.re-(a^3/b)*w.im)/(a^2-b^2) = w.re at h1
  change (-(a*b)*w.re+a^2*w.im)/(a^2-b^2) = w.im at h2
  have h1' : b^3*w.re-a^3*w.im = 0 := by
    field_simp at h1
    nlinarith only [h1]
  have h2' : -a*w.re+b*w.im = 0 := by
    have hh : b * (-a*w.re+b*w.im) = 0 := by
      field_simp at h2
      nlinarith only [h2]
    exact (mul_eq_zero.mp hh).resolve_left hb
  have hp : (b^4-a^4)*w.re = 0 := by
    linear_combination b*h1' + a^3*h2'
  have hn : b^4-a^4 ≠ 0 := by
    have he : b^4-a^4 = -(a^2-b^2)*(a^2+b^2) := by ring
    rw [he, hab, mul_one]
    exact neg_ne_zero.mpr hg0
  have hx : w.re = 0 := (mul_eq_zero.mp hp).resolve_left hn
  have hy : w.im = 0 := by
    rw [hx] at h2'
    have : b*w.im = 0 := by linarith only [h2']
    exact (mul_eq_zero.mp this).resolve_left hb
  apply Complex.ext <;> simp [hx, hy]

/-- The longitudinal and transverse components cancel by the endpoint equation. -/
theorem rp_add_rb {a b t : ℝ} (hb : b ≠ 0) (hab : a^2+b^2=1)
    (u1 u2 ur us : ℂ) (hd : us.im = t*(ur.re-us.re)) :
    rp a b t u1 u2 ur us + rb a b t u1 u2 ur us = 0 := by
  have hn := nu_mul hb u1
  apply Complex.ext
  · simp only [rp, rb, turn, weight, qa, vq, j, Complex.add_re, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re, Complex.neg_re]
    simp only [kappa, eta]
    linear_combination (us.re + t*(ur.im-us.im) + -u1.re - a*nu b u1) * hab
  · simp only [rp, rb, turn, weight, qa, vq, j, Complex.add_im, Complex.sub_im,
      Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_im, Complex.neg_im]
    linear_combination -hd + hn
/-- Stationarity implies both atomic residuals vanish. -/
theorem balance {a b t : ℝ} (hb : b ≠ 0) (hab : a^2+b^2=1)
    (hg : 0 < a^2-b^2) (u1 u2 ur us : ℂ)
    (hd : us.im = t*(ur.re-us.re))
    (hs : u1-u2 + mt a b (u2-ur) + turn t (ur-us) = 0) :
    rp a b t u1 u2 ur us = 0 ∧ rb a b t u1 u2 ur us = 0 := by
  have hg0 : a^2-b^2 ≠ 0 := ne_of_gt hg
  have hm : rp a b t u1 u2 ur us + mt a b (rb a b t u1 u2 ur us) = 0 := by
    rw [rb, mt_add, mt_add, mt_smul, mt_smul, mt_vq hb hg0, mt_j hb hg0]
    simp only [mul_zero, add_zero, mul_neg]
    unfold rp
    rw [← hs]
    ring
  have hz := rp_add_rb (a := a) hb hab u1 u2 ur us hd
  have hf : mt a b (rb a b t u1 u2 ur us) = rb a b t u1 u2 ur us := by
    linear_combination hm - hz
  have hr := mt_fixed hb hab hg hf
  exact ⟨by rw [hr, add_zero] at hz; exact hz, hr⟩


