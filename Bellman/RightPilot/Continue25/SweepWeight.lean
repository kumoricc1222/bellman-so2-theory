import Bellman.RightPilot.Continue25.SweepRows

namespace Bellman.RightPilot.Continue25

/-- The mass of the first three rational weights, before rounding to `target`. -/
def Rect.weightSum (r : Rect) : ℚ := r.w 0 + r.w 1 + r.w 2

end Bellman.RightPilot.Continue25
