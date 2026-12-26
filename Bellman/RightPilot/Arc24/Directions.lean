import Bellman.RightPilot.Arc25.Coordinates
import Bellman.RightPilot.Arc25.Curve

open Bellman.SO2 Bellman.RightPilot.Arc25
namespace Bellman.RightPilot.Arc24.Frame

noncomputable section

def U (χ : ℝ) : ℂ := ⟨-Real.cos χ, -Real.sin χ⟩

def W (z χ r : ℝ) : ℂ :=
  U χ + turn (legB z / legA z) (u r - u (endAngle z r))

def V (z χ r : ℝ) : ℂ :=
  u r - (weight (legA z) (legB z) (legB z/legA z) (U χ) (u r)
    (u (endAngle z r)) : ℂ) * vq (legA z) (legB z) -
    (nu (legB z) (U χ) : ℂ) * j (legA z) (legB z)

end
end Bellman.RightPilot.Arc24.Frame
