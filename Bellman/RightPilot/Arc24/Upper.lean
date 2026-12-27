import Bellman.RightPilot.Arc24.Margins
import Bellman.RightPilot.Arc24.ContactGeometry
import Bellman.RightPilot.Arc24.AtThreshold
import Bellman.RightPilot.Continue25.ExactContact

open Set Bellman.SO2
open scoped ENNReal
namespace Bellman.RightPilot.Arc24.Joined
open Continue25.Contact

/-- Coverage by the actual path, for every orientation, including both endpoints. -/
theorem candidate_escapes {z : ℝ} (hz : z ∈ geometric) :
    EscapesAt z (candidate z).toContinuousMap :=
  escape_of_margins hz (Angular.margins (included hz))

/-- This comparison is one-sided. Optimality below the contact event
requires a global lower bound for arbitrary rectifiable competitors. -/
theorem upper {z : ℝ} (hz : z ∈ geometric) :
    Specialization.value z ≤ value z := by
  have hi := (ranges (included hz)).1
  rw [value_eq_optimum_toReal hi.1 hi.2.le, ← candidate_real_length hz]
  apply ENNReal.toReal_mono (candidate_rectifiable hz)
  exact sInf_le ⟨_,candidate_escapes hz,candidate_rectifiable hz,rfl⟩

/-- At the contact event the split-corner path itself is optimal,
including its zero-length leg. -/
theorem solves_at_threshold :
    Solves threshold (candidate threshold).toContinuousMap (value threshold) := by
  have ht : threshold ∈ geometric :=
    ⟨by linarith only [threshold_spec.1.1], le_rfl⟩
  have h := Continue25.Contact.realizes (z := threshold) le_rfl threshold_spec.1.2
  have he : value threshold = Arc25.Atlas.arcLength threshold := by
    rw [← candidate_real_length ht, length_at_threshold]
    exact h.length_eq
  rw [he]
  exact ⟨candidate_rectifiable ht, candidate_escapes ht, h.positive, h.value_eq,
    (candidate_real_length ht).trans he, h.lower⟩

end Bellman.RightPilot.Arc24.Joined
