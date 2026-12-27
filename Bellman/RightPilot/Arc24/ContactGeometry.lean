import Bellman.RightPilot.Arc24.Candidate
import Bellman.RightPilot.Arc24.Harmonic

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Joined
open Arc25 Frame Continue25.Contact
noncomputable section

/-- The selected signed solution satisfies the geometric contacts, including
the common center and both radial contacts. No length sign is required. -/
theorem contacts_geometry {z : ℝ} (hz : z ∈ interval) :
    Contacts24 z (P z) (Q z) (B z) (C z) (D z) (rad25 z) (r z) (s z) := by
  obtain ⟨hz',hr⟩ := ranges hz
  have hc : contacts z (χ z) (r z) (v z,h z,ell z) (d z) := lengths_spec hz
  have hd : d z = d₀ z (r z) + v z * d₁ z (r z) (U (χ z)) :=
    ((contacts_iff hz' hr).mp hc).2
  have hcenter : C z = P z + ((legB z / legA z : ℝ) : ℂ)*Complex.I*(D z-P z) := by
    have hp : pointP (v z*(U (χ z)).re) (v z*(U (χ z)).im) = P z := by
      apply Complex.ext <;> simp only [P,pointP,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    have hd' : pointD z (v z*(U (χ z)).re) (v z*(U (χ z)).im) (r z) = D z := by
      calc
        _ = (⟨0, d₀ z (r z) + v z*d₁ z (r z) (U (χ z))⟩ : ℂ) :=
          pointD_eq (v := v z) (U := U (χ z)) hz' hr
        _ = D z := by rw [← hd]; rfl
    calc
      C z = pointC z (v z*(U (χ z)).re) (v z*(U (χ z)).im) (r z) :=
        (center_eq (v := v z) (U := U (χ z)) hz' hr).symm
      _ = _ := by
        rw [pointC, hd', hp]
  rw [hcenter]
  exact contacts24_of_contacts hc

/-- The fixed angular margins imply escape for the concrete candidate. -/
theorem escape_of_margins {z : ℝ} (hz : z ∈ geometric)
    (hm : Margins z (P z) (Q z) (B z) (D z)) :
    EscapesAt z (candidate z).toContinuousMap := by
  have hi := included hz
  obtain ⟨hz',hr⟩ := ranges hi
  have hs : 0 ≤ s z := (arc_order hi).1.le
  have hsr : s z ≤ r z := (arc_order hi).2.le
  exact escapes ⟨hz'.1, by linarith only [hz'.2]⟩ (contacts_geometry hi) hs hsr hr.2 hm

end
end Bellman.RightPilot.Arc24.Joined
