import Bellman.RightPilot.Arc24.Linear

open Bellman.SO2
namespace Bellman.RightPilot.Arc24.Linear

variable {u w Z₀ Z₁ u₂ C₀ C₁ n : ℂ} {ρ v h ℓ : ℝ}

/-- The two other Cramer identities also hold for a singular system.
No division is performed at this stage. -/
theorem factors (hs : Solves u w Z₀ Z₁ u₂ C₀ C₁ n ρ v h ℓ) :
    v * denom u w Z₁ u₂ C₁ n = vNumer w Z₀ Z₁ u₂ C₀ n ρ ∧
    ℓ * denom u w Z₁ u₂ C₁ n = ellNumer u w Z₀ C₀ C₁ n ρ := by
  obtain ⟨h₁,h₂⟩ := hs
  have hre := congrArg Complex.re h₁
  have him := congrArg Complex.im h₁
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] at hre him
  simp only [dot,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul] at h₂
  simp only [denom,vNumer,ellNumer,det2,dot,Complex.add_re,Complex.add_im]
  constructor
  · linear_combination
      (((Z₁.re+u₂.re)*n.re+(Z₁.im+u₂.im)*n.im)*w.im) * hre -
      (((Z₁.re+u₂.re)*n.re+(Z₁.im+u₂.im)*n.im)*w.re) * him +
      (Z₁.re*w.im-Z₁.im*w.re) * h₂
  · linear_combination
      ((C₁.re*n.re+C₁.im*n.im)*w.im) * hre -
      ((C₁.re*n.re+C₁.im*n.im)*w.re) * him +
      (u.re*w.im-u.im*w.re) * h₂

theorem v_equation (hs : Solves u w Z₀ Z₁ u₂ C₀ C₁ n ρ v h ℓ) :
    v * denom u w Z₁ u₂ C₁ n = vNumer w Z₀ Z₁ u₂ C₀ n ρ :=
  (factors hs).1

theorem ell_equation (hs : Solves u w Z₀ Z₁ u₂ C₀ C₁ n ρ v h ℓ) :
    ℓ * denom u w Z₁ u₂ C₁ n = ellNumer u w Z₀ C₀ C₁ n ρ :=
  (factors hs).2

end Bellman.RightPilot.Arc24.Linear
