import Bellman.RightPilot.Arc25.Coordinates

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Frame
open Bellman.RightPilot.Arc25
noncomputable section

def d₀ (z r : ℝ) := -rad25 z / (cosEnd z r + (legB z/legA z)*sinEnd z r)

def d₁ (z r : ℝ) (U : ℂ) :=
  U.im + U.re * ((sinEnd z r - (legB z/legA z)*cosEnd z r) /
    (cosEnd z r + (legB z/legA z)*sinEnd z r))

def C₀ (z r : ℝ) : ℂ := ⟨-(legB z/legA z)*d₀ z r, 0⟩

def C₁ (z r : ℝ) (U : ℂ) : ℂ :=
  U + ((legB z/legA z : ℝ) : ℂ)*Complex.I*((⟨0,d₁ z r U⟩ : ℂ)-U)

private theorem denominators {z r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) :
    0 < legA z * cosEnd z r + legB z * sinEnd z r ∧
    0 < cosEnd z r + (legB z/legA z)*sinEnd z r := by
  have ha := legA_pos (by linarith only [hz.2] : z < 1)
  have ha2 := legA_sq (by linarith only [hz.2] : z ≤ 1)
  have hb2 := legB_sq hz.1.le
  have hh : 0 < height z r := by
    unfold height
    apply Real.sqrt_pos.mpr
    have hc := mul_le_mul_of_nonneg_left (Real.cos_sq_le_one r) hz.1.le
    linarith only [hc,hz.2]
  have he : legA z * cosEnd z r + legB z * sinEnd z r = height z r := by
    unfold cosEnd sinEnd
    linear_combination (height z r) * (legs_sq hz.1.le (by linarith only [hz.2] : z ≤ 1)) -
      (legA z * Real.cos r) * hb2
  have he' : cosEnd z r + (legB z/legA z)*sinEnd z r =
      (legA z * cosEnd z r + legB z * sinEnd z r) / legA z := by
    field_simp [ha.ne']
    ring
  exact ⟨he.symm ▸ hh, by rw [he',he]; exact div_pos hh ha⟩

theorem pointD_eq {z r v : ℝ} {U : ℂ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (_hr : r ∈ Icc (0:ℝ) 1) :
    pointD z (v*U.re) (v*U.im) r = (⟨0,d₀ z r + v*d₁ z r U⟩ : ℂ) := by
  have ha := legA_pos (by linarith only [hz.2] : z < 1)
  obtain ⟨hden,hden'⟩ := denominators (r := r) hz
  apply Complex.ext
  · rfl
  · change v*U.im + (v*U.re * (legA z*sinEnd z r-legB z*cosEnd z r) -
        legA z*rad25 z) / (legA z*cosEnd z r+legB z*sinEnd z r) =
        d₀ z r + v*d₁ z r U
    have he : cosEnd z r + (legB z/legA z)*sinEnd z r =
        (legA z*cosEnd z r+legB z*sinEnd z r)/legA z := by
      field_simp [ha.ne']
      ring
    have he' : sinEnd z r - (legB z/legA z)*cosEnd z r =
        (legA z*sinEnd z r-legB z*cosEnd z r)/legA z := by
      field_simp [ha.ne']
      ring
    have h0 : d₀ z r = -(legA z*rad25 z)/(legA z*cosEnd z r+legB z*sinEnd z r) := by
      unfold d₀
      rw [he]
      field_simp [ha.ne',hden.ne']
      ring
    have h1 : d₁ z r U = U.im + U.re *
        ((legA z*sinEnd z r-legB z*cosEnd z r)/(legA z*cosEnd z r+legB z*sinEnd z r)) := by
      unfold d₁
      rw [he,he']
      field_simp [ha.ne',hden.ne']
    rw [h0,h1]
    field_simp [hden.ne']
    ring

theorem center_eq {z r v : ℝ} {U : ℂ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    pointC z (v*U.re) (v*U.im) r = C₀ z r + v • C₁ z r U := by
  rw [pointC, pointD_eq hz hr]
  apply Complex.ext <;>
    simp only [pointP, C₀, C₁, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul] <;> ring

end
end Bellman.RightPilot.Arc24.Frame
