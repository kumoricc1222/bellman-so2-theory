import Bellman.RightPilot.Arc24.Physical
import Bellman.RightPilot.Arc24.Segments.Coefficients

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Segments
open Arc25 Frame
noncomputable section

/-- Signed length in the reverse initial radial tangent direction. -/
def tailR (z χ r v h ℓ : ℝ) : ℝ :=
  let B := (v • U χ + h • W z χ r) + ℓ • V z χ r
  let C := C₀ z r + v • C₁ z r (U χ)
  0 - dot (B-C) (u r)

/-- Signed length in the terminal tangent direction. -/
def tailS (z χ r v : ℝ) : ℝ :=
  let C := C₀ z r + v • C₁ z r (U χ)
  let D : ℂ := ⟨0,d₀ z r + v*d₁ z r (U χ)⟩
  dot (D-C) (u (endAngle z r))

theorem tailR_eq (z χ r v h ℓ : ℝ) :
    tailR z χ r v h ℓ = projected z χ r 0 - h * projected z χ r 1 -
      ℓ * projected z χ r 2 + v * projected z χ r 3 := by
  simp [tailR, projected, dot, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

theorem tailS_eq (z χ r v : ℝ) :
    tailS z χ r v = projected z χ r 4 + v * projected z χ r 5 := by
  simp [tailS, projected, dot, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

end
end Bellman.RightPilot.Arc24.Segments
