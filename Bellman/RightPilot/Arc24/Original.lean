import Bellman.RightPilot.Arc24.Event
import Bellman.RightPilot.Arc24.Physical
import Bellman.RightPilot.Arc24.Unit

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Band
open Arc25 Continue25.Contact
noncomputable section

/-- Original four contact equations in the selected frame. Components
are ((v,h,ℓ),d), where d is the signed vertical endpoint coordinate. -/
def original (z : ℝ) (y : (ℝ × ℝ × ℝ) × ℝ) : Prop :=
  contacts z (selected z 0) (selected z 1) y.1 y.2

theorem original_unique {z : ℝ} (hz : z ∈ interval) : ∃! y, original z y := by
  obtain ⟨hz',hr⟩ := ranges hz
  obtain ⟨x,hx,huniq⟩ := unique_lengths hz
  let d := Frame.d₀ z (selected z 1) + x.1*Frame.d₁ z (selected z 1) (Frame.U (selected z 0))
  refine ⟨(x,d),(contacts_iff hz' hr).mpr ⟨hx,rfl⟩,?_⟩
  rintro ⟨w,t⟩ hw
  change contacts z (selected z 0) (selected z 1) w t at hw
  obtain ⟨hw,ht⟩ := (contacts_iff hz' hr).mp hw
  have he := huniq w hw
  subst w
  exact Prod.ext rfl ht

/-- The statement is about contact equations. Feasibility in all directions
and global optimality below the event require additional arguments. -/
theorem original_sign {z : ℝ} (hz : z ∈ interval) {v h ℓ d : ℝ}
    (hc : original z ((v,h,ℓ),d)) :
    (0 < h ↔ z < threshold) ∧ (h = 0 ↔ z = threshold) ∧ (h < 0 ↔ threshold < z) := by
  obtain ⟨hz',hr⟩ := ranges hz
  have he : h = signedLength z :=
    length_of_fits hz (x := (v,h,ℓ)) ((contacts_iff hz' hr).mp hc).1
  rw [he]
  exact length_sign hz

end
end Bellman.RightPilot.Arc24.Band
