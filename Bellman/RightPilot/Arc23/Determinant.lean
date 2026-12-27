import Bellman.RightPilot.Arc23.Active
import Bellman.RightPilot.Arc23.Contacts

open Bellman.SO2
namespace Bellman.RightPilot.Arc23
open Reflection Contacts
noncomputable section

def initialNormal (a b : ℝ) : ℂ := ⟨(ur a b).im,-(ur a b).re⟩

namespace Events.Frame
variable {z a b : ℝ} (h : Frame z a b)

private def p' (z a b : ℝ) : ℂ := ⟨(2*z-1)^2,-4*a*b*z⟩
private def u' (z a b : ℝ) : ℂ := ⟨-4*z^2+6*z-1,2*a*b*(2*z-1)⟩
private def w' (z a b : ℝ) : ℂ := ⟨-(2*z-1)*(8*z^2-10*z+1),-4*a*b*(z-1)*(4*z-1)⟩
private def n' (z a b : ℝ) : ℂ := ⟨-2*a*b*(1-2*z)*(1-4*z),-B z⟩

include h

private theorem p_scaled : d a b • p a b = p' z a b := by
  rw [(force_jumps h.unit h.hb.ne' h.ray).1,smul_sub,smul_smul,
    ← mul_assoc,d_lam h.unit h.hb.ne' h.ray]
  have h4 : b^4 = z^2 := by rw [← h.b2]; ring
  apply Complex.ext
  · simp only [p',v,Complex.sub_re,Complex.smul_re,smul_eq_mul,h.real_part,h4,h.b2]
    unfold B
    linear_combination 2*(8*z^2-8*z+1)*h.b2
  · simp only [p',v,Complex.sub_im,Complex.smul_im,smul_eq_mul,d_ur_im h.ray,h4,h.b2]
    unfold aa
    rw [h.b2]
    ring

private theorem u_scaled : d a b • u2 a b = u' z a b := by
  rw [(force_jumps h.unit h.hb.ne' h.ray).2.1,smul_sub,h.p_scaled,smul_smul,
    d_nu h.unit h.hb.ne' h.ray,h.b2]
  apply Complex.ext
  · simp only [p',u',j,Complex.sub_re,Complex.smul_re,smul_eq_mul]
    linear_combination -(2-8*z)*h.a2
  · simp only [p',u',j,Complex.sub_im,Complex.smul_im,smul_eq_mul]
    ring

private theorem w_scaled : d a b • w a b = w' z a b := by
  rw [(force_jumps h.unit h.hb.ne' h.ray).2.2,smul_sub,h.u_scaled,smul_smul,
    ← mul_assoc,d_lam h.unit h.hb.ne' h.ray]
  have h4 : b^4 = z^2 := by rw [← h.b2]; ring
  apply Complex.ext
  · simp only [u',w',q,Complex.sub_re,Complex.smul_re,smul_eq_mul,h4,h.b2]
    linear_combination 2*(8*z^2-8*z+1)*h.a2
  · simp only [u',w',q,Complex.sub_im,Complex.smul_im,smul_eq_mul,h4,h.b2]
    ring

private theorem n_scaled : d a b • initialNormal a b = n' z a b := by
  apply Complex.ext
  · simp only [initialNormal,n',Complex.smul_re,smul_eq_mul,d_ur_im h.ray,aa,h.b2]
    ring
  · simp only [initialNormal,n',Complex.smul_im,smul_eq_mul,mul_neg,h.real_part]

omit h in
private theorem det_scaled (w u p n : ℂ) (c : ℝ) :
    c^4 * det (matrix a b w u p n) =
    det (matrix a b (c • w) (c • u) (c • p) (c • n)) := by
  have hc (x : ℂ) : (c:ℂ)*x = c • x := by simp
  simp [det,matrix]
  simp only [hc,smul_dot,dot_smul]
  ring

set_option maxHeartbeats 1200000 in
private theorem explicit_det :
    det (matrix a b (w' z a b) (u' z a b) (p' z a b) (n' z a b)) =
      -2*a^2*b*(4*z-1)*(8*z^2-8*z+1)^2*(-D2 z) := by
  have h00 : dot (d₁ a b) (w' z a b) = a*(32*z^3-48*z^2+16*z-1) := by
    simp only [dot,d₁,w']
    linear_combination 4*a*(z-1)*(4*z-1)*h.b2
  have h01 : dot (d₁ a b) (u' z a b) = -a*(4*z-1) := by
    simp only [dot,d₁,u']
    linear_combination -2*a*(2*z-1)*h.b2
  have h10 : b*dot (d₂ a b) (w' z a b)+a*dot (d₃ a b) (w' z a b) =
      (2*z-1)*(8*z^2-10*z+1) := by
    simp only [dot,d₂,d₃,w']
    linear_combination (2*z-1)*(8*z^2-10*z+1)*h.unit
  have h11 : b*dot (d₂ a b) (u' z a b) = z*(8*z^2-12*z+3) := by
    simp only [dot,d₂,u']
    linear_combination -2*b^2*(2*z-1)*h.a2 + (8*z^2-12*z+3)*h.b2
  have h12 : b*dot (d₂ a b) (p' z a b) = -z*(8*z^2-8*z+1) := by
    simp only [dot,d₂,p']
    linear_combination 4*b^2*z*h.a2 - (8*z^2-8*z+1)*h.b2
  simp [det,matrix,h00,h01,h10,h11,h12]
  <;> simp only [dot,w',u',p',n',B,D2]
  <;> ring

theorem determinant :
    d a b ^ 4 * det (matrix a b (w a b) (u2 a b) (p a b) (initialNormal a b)) =
      -2*a^2*b*(4*z-1)*(8*z^2-8*z+1)^2*(-D2 z) := by
  rw [det_scaled,h.w_scaled,h.u_scaled,h.p_scaled,h.n_scaled]
  exact h.explicit_det

theorem nonsingular :
    det (matrix a b (w a b) (u2 a b) (p a b) (initialNormal a b)) ≠ 0 := by
  have ht := (bounds h.mem).hi
  have hn : 4*z-1 ≠ 0 := by linarith only [ht]
  have hl := d_lam h.unit h.hb.ne' h.ray
  have h4 : b^4 = z^2 := by rw [← h.b2]; ring
  rw [h4,h.b2] at hl
  have hq : 8*z^2-8*z+1 ≠ 0 := by linarith only [hl,mul_pos h.positive h.lambda_pos]
  have hd := (bounds h.mem).d.ne'
  have ha := h.ha.ne'
  have hb := h.hb.ne'
  have hh : -2*a^2*b*(4*z-1)*(8*z^2-8*z+1)^2*(-D2 z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)) hb) hn) (pow_ne_zero 2 hq))
      (neg_ne_zero.mpr hd)
  intro he
  exact hh (by rw [← h.determinant,he,mul_zero])

end Events.Frame
end
end Bellman.RightPilot.Arc23
