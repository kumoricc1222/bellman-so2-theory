import Bellman.RightPilot.Arc23.Reflection

open Bellman.SO2
namespace Bellman.RightPilot.Arc23.Reflection
noncomputable section

private theorem v_unit {a b : ℝ} (h : a^2+b^2=1) : dot (v a b) (v a b) = 1 := by
  change b*b+a*a=1
  nlinarith only [h]

private theorem j_unit {a b : ℝ} (h : a^2+b^2=1) : dot (j a b) (j a b) = 1 := by
  change a*a+b*b=1
  nlinarith only [h]

private theorem q_unit {a b : ℝ} (h : a^2+b^2=1) : dot (q a b) (q a b) = 1 := by
  change a*a+(-b)*(-b)=1
  nlinarith only [h]

private theorem jump_coeff {x g : ℂ} {c : ℝ} (hx : dot x x = 1)
    (hg : dot g g = 1) (hy : dot (x - c • g) (x - c • g) = 1)
    (hc : 0 < c) : c = 2 * dot x g := by
  simp only [sub_dot, dot_sub, smul_dot, dot_smul, hx, hg] at hy
  rw [dot_comm g x] at hy
  have he : c * (c - 2 * dot x g) = 0 := by
    linear_combination hy
  have := (mul_eq_zero.mp he).resolve_left (ne_of_gt hc)
  linarith

/-- The nonzero jump between two unit vectors is the reflection jump. -/
theorem jump_reflect {x g : ℂ} {c : ℝ} (hx : dot x x = 1)
    (hg : dot g g = 1) (hy : dot (x - c • g) (x - c • g) = 1)
    (hc : 0 < c) : x - c • g = refl g x := by
  rw [jump_coeff hx hg hy hc]
  rfl

/-- A unit vector perpendicular to (A,B), with positive first coordinate,
is the selected reflected ray when B is positive. -/
theorem ray_unique {a b : ℝ} {y : ℂ} (hb : 0 < b) (hb2 : b^2 ≤ 1/2)
    (hy : dot y y = 1) (hyx : 0 < y.re)
    (ho : dot y (⟨-aa a b, -bb b⟩ : ℂ) = 0) : y = ur a b := by
  have hd : 0 < aa a b ^ 2 + bb b ^ 2 := ray_exists hb hb2
  have hd0 : 0 < d a b := Real.sqrt_pos.2 hd
  have hd2 : (d a b)^2 = aa a b ^ 2 + bb b ^ 2 := Real.sq_sqrt hd.le
  have hB : 0 < bb b := bb_pos hb hb2
  have hu : y.re^2 + y.im^2 = 1 := by
    unfold dot at hy
    nlinarith only [hy]
  have hh : aa a b * y.re + bb b * y.im = 0 := by
    change y.re * (-aa a b) + y.im * (-bb b) = 0 at ho
    linarith only [ho]
  have hs : (d a b * y.re)^2 = (bb b)^2 := by
    rw [mul_pow, hd2]
    linear_combination (bb b)^2 * hu + (aa a b*y.re-bb b*y.im) * hh
  have hr : d a b * y.re = bb b :=
    (sq_eq_sq₀ (mul_nonneg hd0.le hyx.le) hB.le).mp hs
  have hi : d a b * y.im = -aa a b := by
    have he : bb b * (d a b * y.im + aa a b) = 0 := by
      linear_combination (d a b) * hh - (aa a b) * hr
    have := (mul_eq_zero.mp he).resolve_left (ne_of_gt hB)
    linarith
  apply Complex.ext
  · change y.re = bb b / d a b
    apply (eq_div_iff (ne_of_gt hd0)).mpr
    nlinarith only [hr]
  · change y.im = -aa a b / d a b
    apply (eq_div_iff (ne_of_gt hd0)).mpr
    nlinarith only [hi]

/-- Reverse the three positive unit-force jumps. The first coordinate fixes
the sign of the ray, including when A vanishes. -/
theorem reverse {a b l n : ℝ} {y p₀ u₂ w₀ : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hab : a^2+b^2=1) (hb2 : b^2 ≤ 1/2)
    (hl : 0 < l) (hn : 0 < n) (hyx : 0 < y.re)
    (hy : dot y y = 1) (hp : dot p₀ p₀ = 1)
    (hu : dot u₂ u₂ = 1) (hw : dot w₀ w₀ = 1)
    (ep : p₀ = y - (l*b) • v a b)
    (eu : u₂ = p₀ - n • j a b)
    (ew : w₀ = u₂ - (l*a) • q a b) :
    y = ur a b ∧ l = lam a b ∧ n = nu a b ∧ w₀ = w a b := by
  have hp' : dot (y - (l*b) • v a b) (y - (l*b) • v a b) = 1 := by simpa only [ep] using hp
  have hu' : dot (p₀ - n • j a b) (p₀ - n • j a b) = 1 := by simpa only [eu] using hu
  have hw' : dot (u₂ - (l*a) • q a b) (u₂ - (l*a) • q a b) = 1 := by simpa only [ew] using hw
  have h₁ := jump_coeff hy (v_unit hab) hp' (mul_pos hl hb)
  have h₂ := jump_coeff hp (j_unit hab) hu' hn
  have h₃ := jump_coeff hu (q_unit hab) hw' (mul_pos hl ha)
  have e₁ : p₀ = refl (v a b) y := ep.trans (jump_reflect hy (v_unit hab) hp' (mul_pos hl hb))
  have e₂ : u₂ = refl (j a b) p₀ := eu.trans (jump_reflect hp (j_unit hab) hu' hn)
  have e₃ : w₀ = refl (q a b) u₂ := ew.trans (jump_reflect hu (q_unit hab) hw' (mul_pos hl ha))
  have hratio : b * dot u₂ (q a b) = a * dot y (v a b) := by
    linear_combination (a/2)*h₁ - (b/2)*h₃
  rw [e₂, e₁, refl_adjoint, refl_adjoint] at hratio
  have ho : dot y (⟨-aa a b, -bb b⟩ : ℂ) = 0 := by
    rw [← reflection_identity hab, dot_sub, dot_smul, dot_smul]
    linarith only [hratio]
  have ey : y = ur a b := ray_unique hb hb2 hy hyx ho
  have el : l = lam a b := by
    unfold lam
    apply (eq_div_iff (ne_of_gt hb)).mpr
    rw [← ey]
    exact h₁
  have en : n = nu a b := by
    unfold nu
    change n = 2 * dot (refl (v a b) (ur a b)) (j a b)
    rw [← ey, ← e₁]
    exact h₂
  refine ⟨ey, el, en, ?_⟩
  unfold w u2 p
  rw [e₃, e₂, e₁, ey]

end
end Bellman.RightPilot.Arc23.Reflection
