import Bellman.SO2.S28.SlotDirections
import Bellman.SO2.S28.ArcProjections

/-! The atomic part of the A certificate and its compatibility with the
arc endpoints. Coordinates are taken in the upper-normal frame. -/

namespace Bellman.SO2.S28

open Set

noncomputable def atomA (z : ℝ) : ℂ := ⟨1-z,legA z*legB z⟩
noncomputable def atomB (z : ℝ) : ℂ := ⟨z,-(legA z*legB z)⟩

noncomputable def forestMass (z p q : ℝ) : ℝ :=
  (2*legB z*Real.cos p-legB z*Real.cos q-3*legA z*Real.sin q)/legA z

noncomputable def splitMass (q : ℝ) : ℝ := -2*Real.sin q

theorem atomA_add_atomB (z : ℝ) : atomA z + atomB z = 1 := by
  apply Complex.ext <;> simp [atomA,atomB]

theorem atomA_polar {z : ℝ} (hz : z ∈ parameterBand) :
    atomA z = legA z • cis (Real.arcsin (legB z)) := by
  have hθ := markDirection_eq hz S29.Mark.p
  rw [markDirection,markAngle] at hθ
  rw [← hθ]
  apply Complex.ext
  · have ha := legA_sq (show z ≤ 1 by linarith only [hz.2])
    simp [atomA,secondNormal,pow_two] at ha ⊢
    exact ha.symm
  · simp [atomA,secondNormal]

theorem atomB_polar {z : ℝ} (hz : z ∈ parameterBand) :
    atomB z = legB z • cis (Real.arcsin (legB z)-Real.pi/2) := by
  have hθ := markDirection_eq hz S29.Mark.s
  rw [markDirection,markAngle,show Real.arcsin (legB z)+3*Real.pi/2 =
      (Real.arcsin (legB z)-Real.pi/2)+2*Real.pi by ring,cis_periodic] at hθ
  rw [← hθ]
  apply Complex.ext
  · have hb := legB_sq (show 0 ≤ z by linarith only [hz.1])
    simp [atomB,firstNormal,pow_two] at hb ⊢
    exact hb.symm
  · simp [atomB,firstNormal]
    ring

/-- After the two initial old atoms, the arc endpoint and the still
unprocessed leg loads account for the full remaining force. This is one
algebraic consequence of the contact equation. -/
theorem a_initial_atomic_identity {z p q : ℝ} (hz : z ∈ parameterBand)
    (hc : contactEquation z p q = 0) :
    forestMass z p q • atomA z - (splitMass q : ℂ) =
      tangent p + (atomB z-atomA z)*(tangent p-tangent q) := by
  have hz₀ : 0 ≤ z := by linarith only [hz.1]
  have hz₁ : z < 1 := by linarith only [hz.2]
  have ha := legA_sq hz₁.le
  have hb := legB_sq hz₀
  have ha₀ := (legA_pos hz₁).ne'
  unfold contactEquation at hc
  apply Complex.ext <;> simp only [forestMass,splitMass,atomA,atomB,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    tangent_re,tangent_im,sub_zero]
  · rw [← ha]
    field_simp [ha₀]
    linear_combination legA z * legB z * hc +
      (-legA z*(Real.sin q+2*Real.sin p))*hb +
      (-legA z*(Real.sin p+2*Real.sin q))*ha
  · field_simp [ha₀]
    linear_combination -(legA z)^2 * hc +
      legA z * (2*Real.cos p-Real.cos q) * hb +
      legA z * Real.cos q * ha

/-- The full terminal atom group is independent of the transferred
weight, and its arc tail starts exactly at the final unit tangent. -/
theorem a_terminal_atomic_identity {z p q τ : ℝ} (hz : z ∈ parameterBand)
    (hc : contactEquation z p q = 0) :
    -(forestMass z p q-splitMass q+τ) • atomB z +
      (splitMass q-τ) • atomA z + ((forestMass z p q-2*splitMass q+τ : ℝ) : ℂ) -
      2*atomB z*(tangent p-tangent q) = tangent q := by
  have hb := atomA_add_atomB z
  have hA := a_initial_atomic_identity hz hc
  have hterm :
      -(forestMass z p q-splitMass q+τ) • atomB z +
          (splitMass q-τ) • atomA z + ((forestMass z p q-2*splitMass q+τ : ℝ) : ℂ) =
        forestMass z p q • atomA z - (splitMass q : ℂ) := by
    rw [show atomB z = 1-atomA z by rw [← hb]; abel]
    simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_neg,Complex.ofReal_ofNat]
    ring
  rw [hterm,hA,show atomB z = 1-atomA z by rw [← hb]; abel]
  ring

end Bellman.SO2.S28
