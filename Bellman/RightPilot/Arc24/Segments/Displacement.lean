import Bellman.RightPilot.Arc24.Segments.Projections

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Segments
open Arc25 Frame
noncomputable section

/-- A point on the supporting line differs from the radial contact by its
signed tangential projection. -/
theorem contact_displacement {θ ρ : ℝ} {X C : ℂ}
    (h : dot (n θ) (X-C) = ρ) :
    X - (C + ρ • n θ) = dot (X-C) (u θ) • u θ := by
  rw [← h]
  apply Complex.ext <;>
    simp only [dot, n, u, cis_re, cis_im, Real.cos_neg, Real.sin_neg,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  · linear_combination -(X.re-C.re) * Real.sin_sq_add_cos_sq θ
  · linear_combination -(X.im-C.im) * Real.sin_sq_add_cos_sq θ

/-- The two signed projections are the actual directed displacements between
the straight segments and the circular arc at contact. -/
theorem tail_displacements (z χ r v h ℓ : ℝ) :
    let B := (v • U χ + h • W z χ r) + ℓ • V z χ r
    let C := C₀ z r + v • C₁ z r (U χ)
    let D : ℂ := ⟨0,d₀ z r + v*d₁ z r (U χ)⟩
    dot (n r) (B-C) = rad25 z →
    dot (n (endAngle z r)) (D-C) = rad25 z →
    (C + rad25 z • n r) - B = tailR z χ r v h ℓ • u r ∧
    D - (C + rad25 z • n (endAngle z r)) = tailS z χ r v • u (endAngle z r) := by
  dsimp only
  intro hr hs
  constructor
  · rw [show (C₀ z r + v • C₁ z r (U χ) + rad25 z • n r) -
        (v • U χ + h • W z χ r + ℓ • V z χ r) =
        -((v • U χ + h • W z χ r + ℓ • V z χ r) -
          (C₀ z r + v • C₁ z r (U χ) + rad25 z • n r)) by abel,
      contact_displacement hr]
    simp only [tailR, zero_sub, neg_smul]
  · rw [contact_displacement hs]
    rfl

end
end Bellman.RightPilot.Arc24.Segments
