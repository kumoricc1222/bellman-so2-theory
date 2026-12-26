import Bellman.RightPilot.Arc25.ThirdTransition
import Bellman.RightPilot.Arc25.ThirdPoints
import Bellman.RightPilot.Arc25.SharedEvent

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.Specialization
namespace Bellman.RightPilot.Arc25.Atlas

/-- This zero is defined on the S25 branch. Identification with the
degenerating path in the next branch is a separate assertion. -/
theorem unique_onset : ∃! c, c ∈ Icc (1709/10000 : ℝ) (119/500) ∧ leg3 c = 0 :=
  unique_leg3_zero third_left_negative third_right_positive

noncomputable def onset : ℝ := Classical.choose unique_onset.exists

theorem onset_spec : onset ∈ Ioo (1709/10000 : ℝ) (171/1000) ∧ leg3 onset = 0 := by
  obtain ⟨c,⟨hc,h0⟩,_⟩ := leg3_zero_in_initial third_left_negative third_right_positive
  have heq : onset = c := unique_onset.unique (Classical.choose_spec unique_onset.exists)
    ⟨⟨hc.1.le,by linarith only [hc.2]⟩,h0⟩
  rw [heq]
  have hp : 0 < leg3 (171/1000) := third_right_positive
  have h : c < 171/1000 := (leg3_strict.lt_iff_lt (Ioo_subset_Icc_self hc)
    (by norm_num : (171/1000:ℝ) ∈ Icc (1709/10000:ℝ) (174025/1000000))).mp
      (h0.trans_lt hp)
  exact ⟨⟨hc.1,h⟩,h0⟩

private theorem onset_initial : onset ∈ Ioo (1709/10000 : ℝ) (174025/1000000) :=
  ⟨onset_spec.1.1,by linarith only [onset_spec.1.2]⟩

theorem leg3_sign {z : ℝ} (hz : z ∈ Icc (1709/10000 : ℝ) (119/500)) :
    (leg3 z < 0 ↔ z < onset) ∧ (leg3 z = 0 ↔ z = onset) ∧ (0 < leg3 z ↔ onset < z) := by
  have h₁ : z < onset → leg3 z < 0 :=
    leg3_negative_before onset_initial onset_spec.2 hz.1
  have h₂ : onset < z → 0 < leg3 z := by
    intro h
    rcases le_total z (174025/1000000) with le | ge
    · exact onset_spec.2.symm.trans_lt
        (leg3_strict (Ioo_subset_Icc_self onset_initial) ⟨hz.1,le⟩ h)
    · exact third_tail_pos (by linarith only [ge]) hz.2
  rcases lt_trichotomy z onset with h | h | h
  · have := h₁ h
    exact ⟨iff_of_true this h,iff_of_false this.ne h.ne,
      iff_of_false (not_lt_of_ge this.le) (not_lt_of_ge h.le)⟩
  · rw [h,onset_spec.2]
    simp
  · have := h₂ h
    exact ⟨iff_of_false (not_lt_of_ge this.le) (not_lt_of_ge h.le),
      iff_of_false this.ne' h.ne',iff_of_true this h⟩

theorem arc_from_onset {z : ℝ} (lo : onset ≤ z) (hi : z ≤ 119/500) :
    Rectifiable (arcPath z) ∧ EscapesAt z (arcPath z) ∧
    length (arcPath z) = ENNReal.ofReal (arcLength z) ∧
    (length (arcPath z)).toReal = arcLength z :=
  selected_upper_from_zero onset_initial onset_spec.2 lo hi

/-- The full proposed S25 realization, including the zero straight
segment and the upper endpoint where the two feasible lengths agree. -/
theorem arc_to_crossing {z : ℝ} (lo : onset ≤ z) (hi : z ≤ crossing) :
    Rectifiable (arcPath z) ∧ EscapesAt z (arcPath z) ∧
    length (arcPath z) = ENNReal.ofReal (arcLength z) ∧
    (length (arcPath z)).toReal = arcLength z :=
  arc_from_onset lo (hi.trans crossing_spec.1.2.le)

theorem value_le_arc {z : ℝ} (lo : onset ≤ z) (hi : z ≤ 119/500) : value z ≤ arcLength z := by
  obtain ⟨hr,he,_,hv⟩ := arc_from_onset lo hi
  have h0 : 0 < z := by linarith only [lo,onset_spec.1.1]
  rw [value_eq_optimum_toReal h0 (by linarith only [hi]),← hv]
  exact ENNReal.toReal_mono hr (sInf_le ⟨arcPath z,he,hr,rfl⟩)

end Bellman.RightPilot.Arc25.Atlas
