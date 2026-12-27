import Bellman.RightPilot.Arc24.Left.Lengths
import Bellman.RightPilot.Arc24.JoinedContact
import Bellman.RightPilot.Arc24.Segments.Displacement

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24
open Arc25 Frame Segments Continue25.Contact
noncomputable section

/-- Recover both directed tangent displacements from the four original
contact equations, including the terminal vertical coordinate. -/
theorem actual_tangents {z χ r v h ℓ d : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2))
    (hr : r ∈ Icc (0:ℝ) 1) (hc : contacts z χ r (v,h,ℓ) d) :
    let B := (v • U χ + h • W z χ r) + ℓ • V z χ r
    let C := C₀ z r + v • C₁ z r (U χ)
    (C + rad25 z • n r) - B = tailR z χ r v h ℓ • u r ∧
      (⟨0,d⟩ : ℂ) - (C + rad25 z • n (endAngle z r)) = tailS z χ r v • u (endAngle z r) := by
  have hd : d = d₀ z r + v*d₁ z r (U χ) := ((contacts_iff hz hr).mp hc).2
  subst d
  have he : v • U χ + ((legB z / legA z : ℝ) : ℂ)*Complex.I*
      ((⟨0,d₀ z r + v*d₁ z r (U χ)⟩ : ℂ) - v • U χ) =
      C₀ z r + v • C₁ z r (U χ) := by
    rw [← center_eq hz hr,pointC,pointD_eq hz hr]
    have hp : pointP (v*(U χ).re) (v*(U χ).im) = v • U χ := by
      apply Complex.ext <;> simp only [pointP,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    rw [hp]
  dsimp only [contacts] at hc
  rw [he] at hc
  exact tail_displacements z χ r v h ℓ hc.2.1 hc.2.2

namespace Joined

theorem other_positive {z v h ℓ d : ℝ} (hz : z ∈ interval) (hc : original z ((v,h,ℓ),d)) :
    0 < v ∧ 0 < ℓ ∧ 0 < tailR z (selected z 0) (selected z 1) v h ℓ ∧
      0 < tailS z (selected z 0) (selected z 1) v := by
  obtain ⟨hz',hr⟩ := ranges hz
  have hx : configuration z (selected z 0) (selected z 1) (v,h,ℓ) :=
    ((contacts_iff hz' hr).mp hc).1
  rcases le_total z (21/100:ℝ) with h₁|h₁
  · have hl : z ∈ Left.interval := ⟨hz.1,h₁⟩
    rw [of_left hl] at hx ⊢
    exact Left.other_positive hl hx
  · have hb : z ∈ Band.interval := ⟨h₁,hz.2⟩
    rw [of_right hb] at hx ⊢
    obtain ⟨hv,he⟩ := Band.front_positive hb (v := v) (h := h) (ℓ := ℓ) hx
    exact ⟨hv,he,Segments.tail_positive hb hx⟩

private theorem norm_of_step {t : ℝ} {u : ℂ} (ht : 0 ≤ t) (hu : ‖u‖ = 1) :
    ‖t • u‖ = t := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hu, mul_one]

/-- Actual Euclidean lengths of all five straight pieces on the
nonnegative side of the event. No direction of motion is assigned by
normalizing a zero displacement. -/
theorem straight_lengths {z v h ℓ d : ℝ} (hz : z ∈ interval) (ha : z ≤ threshold)
    (hc : original z ((v,h,ℓ),d)) :
    let χ := selected z 0
    let r := selected z 1
    let P := v • U χ
    let Q := P + h • W z χ r
    let B := Q + ℓ • V z χ r
    let C := C₀ z r + v • C₁ z r (U χ)
    let D : ℂ := ⟨0,d⟩
    let A := C + rad25 z • n r
    let E := C + rad25 z • n (endAngle z r)
    ‖P‖ = v ∧ ‖Q-P‖ = h ∧ ‖B-Q‖ = ℓ ∧
      ‖A-B‖ = tailR z χ r v h ℓ ∧ ‖D-E‖ = tailS z χ r v := by
  obtain ⟨hz',hr⟩ := ranges hz
  obtain ⟨hv,he,har,has⟩ := other_positive hz hc
  have hh : 0 ≤ h := le_of_not_gt fun hn => (not_lt_of_ge ha) ((original_sign hz hc).2.2.mp hn)
  obtain ⟨hu,hw,ht⟩ := unit_directions hz
  have hu' (t : ℝ) : ‖u t‖ = 1 := by simp [u]
  obtain ⟨hA,hE⟩ := actual_tangents hz' hr (v := v) (h := h) (ℓ := ℓ) (d := d) hc
  dsimp only
  rw [hA,hE,add_sub_cancel_left,add_sub_cancel_left]
  exact ⟨norm_of_step hv.le hu,norm_of_step hh hw,norm_of_step he.le ht,
    norm_of_step har.le (hu' _),norm_of_step has.le (hu' _)⟩

end Joined
end
end Bellman.RightPilot.Arc24
