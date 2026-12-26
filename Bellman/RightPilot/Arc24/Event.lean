import Bellman.RightPilot.Arc24.Configuration
import Bellman.RightPilot.Arc24.Signs
import Bellman.RightPilot.Arc24.Frame

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Band
open Arc25 Continue25.Contact
noncomputable section

theorem ranges {z : ℝ} (hz : z ∈ interval) :
    z ∈ Ioo (0:ℝ) (1/2) ∧ selected z 1 ∈ Icc (0:ℝ) 1 := by
  have hd := domain.mp (spec hz).1
  exact ⟨⟨lt_of_lt_of_le (by norm_num) hz.1, lt_of_le_of_lt hz.2 (by norm_num)⟩,
    Icc_subset_Icc (by norm_num) (by norm_num) hd.2.1⟩

def fits (z : ℝ) := configuration z (selected z 0) (selected z 1)

/-- Uniqueness of all three signed segment lengths, before positivity
or any support and calibration tests. -/
theorem unique_lengths {z : ℝ} (hz : z ∈ interval) : ∃! x, fits z x := by
  obtain ⟨hz',hr⟩ := ranges hz
  have hd := (den_pos hz).ne'
  unfold denominator at hd
  rw [Frame.den_eq hz' hr] at hd
  exact Linear.existsUnique_solves hd

theorem length_of_fits {z : ℝ} (hz : z ∈ interval) {x : ℝ × ℝ × ℝ}
    (hx : fits z x) : x.2.1 = signedLength z := by
  obtain ⟨hz',hr⟩ := ranges hz
  rw [length_eq, eq_div_iff (den_pos hz).ne']
  unfold numerator denominator
  rw [Frame.num_eq hz' hr, Frame.den_eq hz' hr]
  exact Linear.length_equation hx

theorem length_zero : signedLength threshold = 0 := by
  obtain ⟨v,ℓ,_,_,h⟩ := collapsed_configuration
  exact (length_of_fits threshold_mem (x := (v,0,ℓ)) h).symm

theorem num_zero : numerator threshold = 0 := by
  have h := length_zero
  rw [length_eq, div_eq_zero_iff] at h
  exact h.resolve_right (den_pos threshold_mem).ne'

/-- On the entire signed extension the inserted segment is positive
precisely on the left of the terminal force threshold. -/
theorem length_sign {z : ℝ} (hz : z ∈ interval) :
    (0 < signedLength z ↔ z < threshold) ∧
    (signedLength z = 0 ↔ z = threshold) ∧
    (signedLength z < 0 ↔ threshold < z) := by
  rcases lt_trichotomy z threshold with h|h|h
  · have ha := num_decreases hz threshold_mem h
    rw [num_zero] at ha
    have hp : 0 < signedLength z := by rw [length_eq]; exact div_pos ha (den_pos hz)
    exact ⟨iff_of_true hp h, iff_of_false hp.ne' h.ne,
      iff_of_false (not_lt_of_ge hp.le) (not_lt_of_ge h.le)⟩
  · subst z
    simp [length_zero]
  · have ha := num_decreases threshold_mem hz h
    rw [num_zero] at ha
    have hn : signedLength z < 0 := by rw [length_eq]; exact div_neg_of_neg_of_pos ha (den_pos hz)
    exact ⟨iff_of_false (not_lt_of_ge hn.le) (not_lt_of_ge h.le),
      iff_of_false hn.ne h.ne', iff_of_true hn h⟩

theorem unique_event : ∃! z : ℝ, z ∈ interval ∧ signedLength z = 0 :=
  ⟨threshold, ⟨threshold_mem,length_zero⟩, fun _ h => (length_sign h.1).2.1.mp h.2⟩

end
end Bellman.RightPilot.Arc24.Band
