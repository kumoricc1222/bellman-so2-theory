import Bellman.RightPilot.Arc24.Configuration

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24
open Arc25 Frame
noncomputable section

/-- The four original scalar contacts, before the linear eliminations.
The endpoint D is allowed to be any point on the prescribed vertical. -/
def contacts (z χ r : ℝ) (x : ℝ × ℝ × ℝ) (d : ℝ) : Prop :=
  let P := x.1 • U χ
  let Q := P + x.2.1 • W z χ r
  let B := Q + x.2.2 • V z χ r
  let D : ℂ := ⟨0,d⟩
  let C := P + ((legB z / legA z : ℝ) : ℂ)*Complex.I*(D-P)
  (-legA z * B.re - legB z * B.im = 1 ∧
    legB z * (-legB z * B.re - legA z * B.im) +
      legA z * (-legA z * Q.re + legB z * Q.im) = 1) ∧
    dot (n r) (B-C) = rad25 z ∧ dot (n (endAngle z r)) (D-C) = rad25 z

open private denominators from Bellman.RightPilot.Arc24.Center in
private theorem last_iff {z r v d : ℝ} {T : ℂ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) :
    let P := v • T
    let D : ℂ := ⟨0,d⟩
    let C := P + ((legB z / legA z : ℝ) : ℂ)*Complex.I*(D-P)
    dot (n (endAngle z r)) (D-C) = rad25 z ↔ d = d₀ z r + v*d₁ z r T := by
  obtain ⟨hc,hs,_⟩ := endAngle_spec hz hr
  have hk := (denominators (r := r) hz).2.ne'
  have he :
      dot (n (endAngle z r)) ((⟨0,d⟩ : ℂ) - (v • T +
        ((legB z / legA z : ℝ) : ℂ)*Complex.I*((⟨0,d⟩ : ℂ) - v • T))) - rad25 z =
      (cosEnd z r + (legB z/legA z)*sinEnd z r) * (d₀ z r + v*d₁ z r T - d) := by
    simp only [dot,n,u,cis_re,cis_im,Real.cos_neg,Real.sin_neg,hc,hs,Complex.neg_re,
      Complex.neg_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,d₀,d₁]
    generalize legB z / legA z = t at hk ⊢
    field_simp [hk]
    ring
  dsimp only
  rw [← sub_eq_zero, he,mul_eq_zero, or_iff_right hk, sub_eq_zero, eq_comm]

/-- Both implications hold for arbitrary signed lengths. No positivity or
convexity of the polygonal part is assumed. -/
theorem contacts_iff {z χ r d : ℝ} {x : ℝ × ℝ × ℝ}
    (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1) :
    contacts z χ r x d ↔ configuration z χ r x ∧ d = d₀ z r + x.1*d₁ z r (U χ) := by
  let P := x.1 • U χ
  let Q := P + x.2.1 • W z χ r
  let B := Q + x.2.2 • V z χ r
  let C := P + ((legB z / legA z : ℝ) : ℂ)*Complex.I*((⟨0,d⟩ : ℂ)-P)
  have hat := atomic_iff (z := z) (Q := Q) (B := B) (ℓ := x.2.2)
    (V := V z χ r) hz rfl
  have hlast := last_iff (d := d) (v := x.1) (T := U χ) hz hr
  dsimp only at hlast
  dsimp only [contacts]
  rw [hat, hlast, ← and_assoc]
  apply and_congr_left
  intro hd
  have hcenter : C = C₀ z r + x.1 • C₁ z r (U χ) := by
    rw [← center_eq hz hr, pointC, pointD_eq hz hr]
    have hp : pointP (x.1*(U χ).re) (x.1*(U χ).im) = P := by
      apply Complex.ext <;> simp only [P,pointP,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    unfold C
    rw [hd,hp]
  unfold configuration Linear.Solves
  apply and_congr_right
  intro hq
  change dot (n r) (B-C) = rad25 z ↔ _
  have hb : B = Z₀ z + x.2.2 • (Z₁ z (V z χ r) + V z χ r) := by
    change Q + _ = _
    rw [show Q = _ from hq, smul_add, add_assoc]
  rw [hb,hcenter, dot_comm, sub_sub]

end
end Bellman.RightPilot.Arc24
