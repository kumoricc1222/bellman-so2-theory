import Bellman.RightPilot.Arc24.Secants
import Bellman.RightPilot.Arc24.LengthFormula

namespace Bellman.RightPilot.Arc24.Band

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem num_check : decreasing Length.numerator = some true := by decide +kernel
theorem den_check : positive Length.denominator = true := by decide +kernel
theorem det_check : positive Length.delta = true := by decide +kernel

noncomputable section

def numerator (z : ℝ) := Length.num z (selected z 0) (selected z 1)
def denominator (z : ℝ) := Length.den z (selected z 0) (selected z 1)
def signedLength (z : ℝ) := Length.value z (selected z 0) (selected z 1)

theorem num_decreases : StrictAntiOn numerator interval := by
  simpa only [arg, Length.numerator_eval, numerator] using decreasing_sound num_check

theorem den_pos {z : ℝ} (hz : z ∈ interval) : 0 < denominator z := by
  simpa only [arg, Length.denominator_eval, denominator] using positive_sound den_check hz

theorem det_pos {z : ℝ} (hz : z ∈ interval) :
    0 < Length.det z (selected z 0) (selected z 1) := by
  simpa only [arg, Length.delta_eval] using positive_sound det_check hz

theorem length_eq (z : ℝ) : signedLength z = numerator z / denominator z :=
  (div_eq_mul_inv _ _).symm

end
end Bellman.RightPilot.Arc24.Band
