import Bellman.RightPilot.Arc24.Directions
import Bellman.RightPilot.Arc25.Upper

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Frame
open Arc25

noncomputable section

def price (z χ r : ℝ) : ℝ :=
  weight (legA z) (legB z) (legB z/legA z) (U χ) (u r) (u (endAngle z r))

def atom (z χ : ℝ) : ℝ := nu (legB z) (U χ)

/-- The two interior force jumps, with the same signs as the contact equations. -/
theorem jumps {z χ r : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) (hr : r ∈ Icc (0:ℝ) 1) :
    W z χ r - V z χ r = -((price z χ r : ℂ) * qa (legA z) (legB z)) ∧
    V z χ r - u r = -((price z χ r : ℂ) * vq (legA z) (legB z)) -
      (atom z χ : ℂ)*j (legA z) (legB z) := by
  have hb := (legB_pos hz.1).ne'
  have hab := legs_sq hz.1.le (show z ≤ 1 by linarith only [hz.2])
  have he := endpoint_equation hz hr
  constructor
  · have h := rp_add_rb hb hab (U χ) (V z χ r) (u r) (u (endAngle z r)) he
    have hrb : rb (legA z) (legB z) (legB z/legA z) (U χ) (V z χ r)
        (u r) (u (endAngle z r)) = 0 := by
      unfold rb V
      abel
    rw [hrb,add_zero] at h
    unfold rp at h
    unfold W price
    linear_combination h
  · unfold V price atom
    abel

end
end Bellman.RightPilot.Arc24.Frame
