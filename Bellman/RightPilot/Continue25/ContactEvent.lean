import Bellman.RightPilot.Continue25.ContactIVT
import Bellman.RightPilot.Continue25.ContactPoint
import Bellman.RightPilot.Continue25.Edge91

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25.Contact
open Arc25 Arc25.Atlas

set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem positive_left : 0 < balance (213/1000) :=
  pos_of_check contact_mem (by decide +kernel)

theorem negative_right : balance (1707/8000) < 0 :=
  neg_of_check (edge91 le_rfl (by norm_num)) (by decide +kernel)

/-- This threshold records a zero of the terminal-force residual. The
length comparison with the adjoining five-segment branch is separate. -/
theorem unique_contact :
    ∃! z, z ∈ Ioo (213/1000:ℝ) (1707/8000) ∧ balance z = 0 :=
  unique_of_bracket positive_left negative_right

noncomputable def threshold : ℝ := Classical.choose unique_contact.exists

theorem threshold_spec :
    threshold ∈ Ioo (213/1000:ℝ) (1707/8000) ∧ balance threshold = 0 :=
  Classical.choose_spec unique_contact.exists

theorem sign_iff {z : ℝ} (hz : z ∈ band) : balance z ≤ 0 ↔ threshold ≤ z := by
  have ht : threshold ∈ band := Ioo_subset_Icc_self threshold_spec.1
  constructor
  · intro h
    by_contra! h'
    have hh := balance_decreases hz ht h'
    linarith only [hh,h,threshold_spec.2]
  · intro h
    exact (balance_decreases.antitoneOn ht hz h).trans_eq threshold_spec.2

end Bellman.RightPilot.Continue25.Contact
