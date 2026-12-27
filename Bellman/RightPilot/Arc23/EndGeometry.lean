import Bellman.Triangle.Basic
import Mathlib.Tactic.LinearCombination

open Set Bellman.SO2 Bellman.General
namespace Bellman.RightPilot.Arc23.EndGeometry
noncomputable section

def tangent (c s : ℝ) : ℂ := ⟨c,-s⟩
def normal (c s : ℝ) : ℂ := -J (tangent c s)
def source (a b : ℝ) : ℂ := ⟨-b,a⟩
def initial (b η ν : ℝ) : ℂ := ⟨-η,-b*ν⟩
def v₁ (a _b η _ν c s : ℝ) := (a*s/(1+c)-_b)/(-η)
def P (a b η ν c s : ℝ) : ℂ := v₁ a b η ν c s • initial b η ν
def d (a b η ν c s : ℝ) := (P a b η ν c s).im - (b/a)*(P a b η ν c s).re - 1/a
def D (a b η ν c s : ℝ) : ℂ := ⟨0,d a b η ν c s⟩
def C (a b η ν c s : ℝ) : ℂ :=
  P a b η ν c s + (b/a) • J (D a b η ν c s - P a b η ν c s)
def E (a b η ν c s : ℝ) : ℂ := C a b η ν c s + (1/a) • normal c s

private theorem j_re (x : ℂ) : (J x).re = -x.im := rfl
private theorem j_im (x : ℂ) : (J x).im = x.re := rfl

section
variable {a b η ν c s : ℝ} (ha : 0 < a) (hb : 0 < b)
  (hab : a^2+b^2=1) (hη : 0 < η) (hc : 0 < c) (hs : 0 < s) (hcs : c^2+s^2=1)

include ha hη hc in
theorem px : (P a b η ν c s).re = a*s/(1+c)-b := by
  simp only [P, v₁, initial, Complex.smul_re, smul_eq_mul]
  field_simp [ne_of_gt hη, ne_of_gt (show 0 < 1+c by linarith)]
  <;> ring

include hη in
theorem v₁_eq : v₁ a b η ν c s = (P a b η ν c s).re / (-η) := by
  simp only [P, initial, Complex.smul_re, smul_eq_mul]
  field_simp [ne_of_gt hη]

include hη in
theorem v₁_pos_iff : 0 < v₁ a b η ν c s ↔ a*s/(1+c) < b := by
  unfold v₁
  constructor
  · intro h
    have := (div_pos_iff.mp h)
    rcases this with h | h <;> linarith
  · intro h
    exact div_pos_of_neg_of_neg (sub_neg.mpr h) (neg_neg_of_pos hη)

/-- The terminal tangent and the vertical separation force the chosen abscissa. -/
theorem x_of_tangent {ρ c s x l : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hcs : c^2+s^2=1) (hx : -x+ρ*s = l*c) (hy : -ρ+ρ*c = l*(-s)) :
    x = ρ*s/(1+c) := by
  have h : x*s = ρ*(1-c) := by
    linear_combination -s*hx - c*hy + ρ*hcs
  apply (eq_div_iff (by linarith : 1+c ≠ 0)).2
  apply (mul_left_cancel₀ (ne_of_gt hs))
  linear_combination (1+c)*h - ρ*hcs

include ha hab hη hc in
theorem cx : (C a b η ν c s).re = (1/a)*s/(1+c) := by
  have he : (C a b η ν c s).re =
      ((a^2+b^2)*(P a b η ν c s).re + b) / a^2 := by
    simp only [C, Complex.add_re, Complex.smul_re, smul_eq_mul, j_re,
      Complex.sub_im, D, d]
    field_simp [ne_of_gt ha]
    <;> ring
  rw [he, hab, one_mul, px ha hη hc]
  field_simp [ne_of_gt ha, ne_of_gt (show 0 < 1+c by linarith)]
  <;> ring

include ha in
theorem cy : (C a b η ν c s).im = d a b η ν c s + 1/a := by
  simp only [C, Complex.add_im, Complex.smul_im, smul_eq_mul, j_im,
    Complex.sub_re, D]
  unfold d
  field_simp [ne_of_gt ha]
  ring

include ha in
theorem contact : -a*(D a b η ν c s).im + dot (source a b) (P a b η ν c s) = 1 := by
  simp only [D, dot, source, d]
  field_simp [ne_of_gt ha]
  ring

include ha hab hη hc hs hcs in
theorem tangent_eq : D a b η ν c s - E a b η ν c s =
    ((1/a)*s/(1+c)) • tangent c s := by
  have hx := cx (ν := ν) (s := s) ha hab hη hc
  have hy := cy (b := b) (η := η) (ν := ν) (c := c) (s := s) ha
  apply Complex.ext
  · simp only [E, Complex.sub_re, Complex.add_re, Complex.smul_re, smul_eq_mul,
      normal, J, tangent, Complex.neg_re, D] at *
    rw [hx]
    field_simp [ne_of_gt ha, ne_of_gt (show 0 < 1+c by linarith)]
    ring
  · simp only [E, Complex.sub_im, Complex.add_im, Complex.smul_im, smul_eq_mul,
      normal, J, tangent, Complex.neg_im, D] at *
    rw [hy]
    field_simp [ne_of_gt ha, ne_of_gt (show 0 < 1+c by linarith)]
    linear_combination a*hcs

include ha hab hη hc hs hcs in
theorem tail_length : ‖D a b η ν c s - E a b η ν c s‖ = (1/a)*s/(1+c) := by
  rw [tangent_eq ha hab hη hc hs hcs, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (1/a)*s/(1+c))]
  have h : ‖tangent c s‖ = 1 := by
    have he : ‖tangent c s‖^2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa [tangent, pow_two] using hcs
    nlinarith only [he, norm_nonneg (tangent c s)]
  rw [h, mul_one]

include ha hab hη hc in
theorem cx_pos (hs : 0 < s) : 0 < (C a b η ν c s).re := by
  rw [cx ha hab hη hc]
  positivity

include ha hab hη hc in
/-- Uniqueness on the prescribed ray and vertical line, with signed ray length. -/
theorem unique_position {v d' : ℝ}
    (h₁ : -b*(v*(-η)) + a*(v*(-b*ν)) - a*d' = 1)
    (h₂ : v*(-η) + (b/a)*(v*(-b*ν)-d') = (1/a)*s/(1+c)) :
    v = v₁ a b η ν c s ∧ d' = d a b η ν c s := by
  have hx : v*(-η) = a*s/(1+c)-b := by
    have he : (a^2+b^2)*(v*(-η)) =
        a^2*(v*(-η)+(b/a)*(v*(-b*ν)-d')) - b*(-b*(v*(-η))+a*(v*(-b*ν))-a*d') := by
      field_simp [ne_of_gt ha]
      ring
    rw [hab, one_mul, h₂, h₁] at he
    rw [he]
    field_simp [ne_of_gt ha, ne_of_gt (show 0 < 1+c by linarith)]
    <;> ring
  have hv : v = v₁ a b η ν c s := by
    unfold v₁
    apply (eq_div_iff (neg_ne_zero.mpr (ne_of_gt hη))).2
    exact hx
  refine ⟨hv, ?_⟩
  unfold d
  simp only [P, initial, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  rw [← hv]
  apply (mul_left_cancel₀ (ne_of_gt ha))
  field_simp [ne_of_gt ha]
  nlinarith only [h₁]
end

end
end Bellman.RightPilot.Arc23.EndGeometry
