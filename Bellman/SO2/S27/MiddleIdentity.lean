import Bellman.SO2.S27.MeshCalibration
import Bellman.SO2.S27.VirtualArc
import Bellman.SO2.S28.Transfer

namespace Bellman.SO2.S27
open Set
open S28 (atomA atomB splitMass)

private theorem old_atomic_identity {z l q : ℝ} (hz : z ∈ Ioo 0 1)
    (hc : S28.contactEquation z l q = 0) :
    baseMass z l q • atomA z - (splitMass q : ℂ) =
      tangent l + (atomB z-atomA z)*(tangent l-tangent q) := by
  have ha := legA_sq hz.2.le
  have hb := legB_sq hz.1.le
  have ha₀ := (legA_pos hz.2).ne'
  unfold S28.contactEquation at hc
  apply Complex.ext <;> simp only [baseMass,splitMass,atomA,atomB,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    tangent_re,tangent_im,sub_zero]
  · rw [← ha]
    field_simp [ha₀]
    linear_combination legA z * legB z * hc +
      (-legA z*(Real.sin q+2*Real.sin l))*hb +
      (-legA z*(Real.sin l+2*Real.sin q))*ha
  · field_simp [ha₀]
    linear_combination -(legA z)^2 * hc +
      legA z * (2*Real.cos l-Real.cos q) * hb +
      legA z * Real.cos q * ha

private theorem corner_correction {z : ℝ} (hz : z ∈ Ioo 0 1) (l : ℝ) :
    let D := tangent l-tangent (entryAngle z l)
    cornerMass z l • cis (S28.theta z)-D + 2*atomB z*D = 0 := by
  have hd := corner_force_eq_chord z l
  change tangent l-tangent (entryAngle z l) = cornerMass z l • cis (-S28.theta z) at hd
  dsimp only
  rw [hd]
  have hzB := legB_sq hz.1.le
  have hzA := legA_sq hz.2.le
  have h2r : (2:ℂ).re = 2 := by norm_num
  have h2i : (2:ℂ).im = 0 := by norm_num
  apply Complex.ext <;> simp only [atomB,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.zero_re,
    Complex.zero_im,h2r,h2i,cis_re,cis_im,Real.cos_neg,Real.sin_neg,
    S28.theta_sin hz,S28.theta_cos hz,zero_mul,mul_zero,sub_zero,zero_add,add_zero] <;>
    ring_nf at hzB hzA ⊢
  · linear_combination -(2*legA z*cornerMass z l)*hzB
  · linear_combination -(2*legB z*cornerMass z l)*hzA

/-- Combine the old forest mass, the escaped corner loads and the two
arc chord sums. Before M the remaining split contributes another `-c`. -/
theorem middle_force_base {z l q : ℝ} (hz : z ∈ Ioo 0 1)
    (hc : S28.contactEquation z l q = 0) :
    let p := entryAngle z l
    let ν := cornerMass z l
    let c := splitMass q
    baseMass z l q • atomA z - (2*c : ℝ) +
      ν • cis (S28.theta z) - (tangent l-tangent p) -
      2*atomB z*(tangent p-tangent q) = tangent (-q) := by
  have h0 := old_atomic_identity hz hc
  have h1 := S28.atomA_add_atomB z
  have h2 := corner_correction hz l
  have h3 : tangent q-(splitMass q : ℂ) = tangent (-q) := by
    apply Complex.ext
    · simp only [Complex.sub_re,Complex.ofReal_re,tangent_re,Real.sin_neg,splitMass]
      ring
    · simp only [Complex.sub_im,Complex.ofReal_im,tangent_im,Real.cos_neg,sub_zero]
  dsimp only at h2 ⊢
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination h0 + h3 + h2 - h1*(tangent l-tangent q)


theorem middle_sum_norm_le {ι : Type*} [Fintype ι] {z l q τ : ℝ} (hz : z ∈ Ioo 0 1)
    (hc : S28.contactEquation z l q = 0) (u mass : ι → ℝ)
    (hτ : 0 ≤ τ) (hτq : τ ≤ -Real.sin q) (hq : 0 ≤ Real.cos q)
    (hu : ∀ i, u i ∈ Icc 0 Real.pi) (hm : ∀ i, 0 ≤ mass i) (hsum : ∑ i, mass i ≤ τ) :
    let p := entryAngle z l
    let ν := cornerMass z l
    let c := splitMass q
    ‖baseMass z l q • atomA z - (2*c : ℝ) + ν • cis (S28.theta z) -
      (tangent l-tangent p) - 2*atomB z*(tangent p-tangent q) + (τ : ℂ) -
      ∑ i, mass i • cis (u i)‖ ≤ 1 := by
  dsimp only
  rw [middle_force_base hz hc]
  exact S28.transferred_middle_norm_le u mass hτ hτq hq hu hm hsum

/-- The full old terminal group, the two arc chord sums, and both
unvisited corner sources restore the terminal unit tangent. -/
theorem terminal_force_base {z l q : ℝ} (hz : z ∈ Ioo 0 1)
    (hc : S28.contactEquation z l q = 0) :
    let p := entryAngle z l
    let ν := cornerMass z l
    let c := splitMass q
    baseMass z l q • atomA z - (c : ℂ) +
      ν • cis (S28.theta z) - (tangent l-tangent p) -
      2*atomB z*(tangent p-tangent q) = tangent q := by
  have h0 := old_atomic_identity hz hc
  have h1 := S28.atomA_add_atomB z
  have h2 := corner_correction hz l
  dsimp only at h2 ⊢
  linear_combination h0 + h2 - h1*(tangent l-tangent q)

end Bellman.SO2.S27
