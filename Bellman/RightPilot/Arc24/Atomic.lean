import Bellman.RightPilot.Arc25.Coordinates

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Frame

noncomputable section

def Z₀ (z : ℝ) : ℂ := ⟨-1,(legA z-1)/legB z⟩

def Z₁ (z : ℝ) (V : ℂ) : ℂ :=
  ⟨-z*V.re-legA z*legB z*V.im, -(legA z)^3/legB z*V.re-z*V.im⟩

private theorem scalar_iff {a b z x y X Y ℓ : ℝ}
    (hb : b ≠ 0) (hab : a^2+b^2 = 1) (hb2 : b^2 = z) :
    (-a*(x+ℓ*X)-b*(y+ℓ*Y) = 1 ∧
      b*(-b*(x+ℓ*X)-a*(y+ℓ*Y)) + a*(-a*x+b*y) = 1) ↔
      x = -1+ℓ*(-z*X-a*b*Y) ∧ b*y = a-1+ℓ*(-a^3*X-z*b*Y) := by
  have ha2 : a^2 = 1-z := by linarith
  constructor
  · rintro ⟨h₁,h₂⟩
    have hx : x = -1+ℓ*(-z*X-a*b*Y) := by
      linear_combination -h₂ - x*hab - (ℓ*X)*hb2
    refine ⟨hx,?_⟩
    rw [hx] at h₁
    linear_combination -h₁ + (ℓ*(a*X+b*Y))*ha2
  · rintro ⟨hx,hy⟩
    subst x
    constructor
    · linear_combination -hy + (ℓ*(a*X+b*Y))*ha2
    · linear_combination (1+ℓ*z*X+ℓ*a*b*Y)*hab - (ℓ*X)*hb2

/-- Eliminate the two atomic contact equations with `B = Q + ℓ V`. -/
theorem atomic_iff {z ℓ : ℝ} {Q B V : ℂ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hB : B = Q + ℓ • V) :
    (-legA z * B.re - legB z * B.im = 1 ∧
      legB z * (-legB z * B.re - legA z * B.im) +
        legA z * (-legA z * Q.re + legB z * Q.im) = 1) ↔
      Q = Z₀ z + ℓ • Z₁ z V := by
  have hb := (legB_pos hz.1).ne'
  have hab := legs_sq hz.1.le (by linarith only [hz.2])
  have hb2 := legB_sq hz.1.le
  rw [hB]
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  rw [scalar_iff hb hab hb2]
  constructor
  · rintro ⟨hx,hy⟩
    apply Complex.ext
    · simpa only [Z₀,Z₁,Complex.add_re,Complex.smul_re,smul_eq_mul] using hx
    · simp only [Z₀,Z₁,Complex.add_im,Complex.smul_im,smul_eq_mul]
      field_simp [hb]
      linear_combination hy
  · intro h
    have hx := congrArg Complex.re h
    have hy := congrArg Complex.im h
    simp only [Z₀,Z₁,Complex.add_re,Complex.add_im,Complex.smul_re,
      Complex.smul_im,smul_eq_mul] at hx hy
    refine ⟨hx,?_⟩
    field_simp [hb] at hy
    linear_combination hy

end
end Bellman.RightPilot.Arc24.Frame
