import Bellman.RightPilot.Arc25.Corner
import Bellman.RightPilot.Arc25.SharedEvent
import Bellman.RightPilot.RefinedFull

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.Specialization
namespace Bellman.RightPilot
open Arc25.Atlas

/-- Choose the circular arc at the tie. The Z path is also optimal there. -/
noncomputable def solution25 (z : ℝ) : Curve × ℝ :=
  if z ≤ crossing then (arcPath z, arcLength z) else solution z

namespace Arc25

/-- The hypotheses on either side of this interface include both endpoints. -/
def SharedOptimum : Prop :=
  ∀ z : ℝ, 237/1000 ≤ z → z ≤ 119/500 →
    Solves z (shorter z) (min (arcLength z) (totalLength z))

theorem SharedOptimum.arc (H : SharedOptimum) {z : ℝ}
    (lo : 237/1000 ≤ z) (hi : z ≤ crossing) : Solves z (arcPath z) (arcLength z) := by
  have hz : z ∈ Icc (237/1000:ℝ) (119/500) := ⟨lo, hi.trans crossing_spec.1.2.le⟩
  have h := H z lo hz.2
  have e : arcLength z ≤ totalLength z :=
    le_of_not_gt (fun h => not_lt_of_ge hi ((shared_crossing hz).2.2.mp h))
  rw [shared_shorter hz, if_pos hi, min_eq_left e] at h
  exact h

theorem SharedOptimum.zigzag (H : SharedOptimum) {z : ℝ}
    (lo : crossing ≤ z) (hi : z ≤ 1/4) : Solves z (zPath z) (totalLength z) := by
  rcases le_total (119/500) z with a|a
  · exact exact26_from_119_500 a hi
  have hz : z ∈ Icc (237/1000:ℝ) (119/500) :=
    ⟨by linarith only [lo,crossing_spec.1.1], a⟩
  have h := H z hz.1 hz.2
  have e : totalLength z ≤ arcLength z :=
    le_of_not_gt (fun h => not_lt_of_ge lo ((shared_crossing hz).1.mp h))
  rw [min_eq_right e] at h
  have hp : 0 < z := by linarith only [hz.1]
  have hu : z < 3/4 := by linarith only [hi]
  have len := length_zPath hp hu
  exact ⟨by rw [Rectifiable, len]; exact ENNReal.ofReal_ne_top,
    zPath_escapes (by linarith only [hz.1]) hi, h.positive, h.value_eq,
    by rw [len, ENNReal.toReal_ofReal h.positive.le], h.lower⟩

theorem SharedOptimum.all (H : SharedOptimum) {z : ℝ}
    (lo : 237/1000 ≤ z) (hi : z ≤ 1/2) :
    Solves z (solution25 z).1 (solution25 z).2 := by
  by_cases h : z ≤ crossing
  · simpa only [solution25, if_pos h] using H.arc lo h
  simp only [solution25, if_neg h]
  rcases le_total z (1/4) with e|e
  · simp only [solution, dif_pos e]
    exact H.zigzag (le_of_not_ge h) e
  · exact solution_from_119_500 (by linarith only [e]) hi

end Arc25
end Bellman.RightPilot
