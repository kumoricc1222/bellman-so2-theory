import Bellman.RightPilot.Arc24.LowFixed.Data0
import Bellman.RightPilot.Arc24.LowFixed.Data1
import Bellman.RightPilot.Arc24.LowFixed.Data2
import Bellman.RightPilot.Arc24.LowFixed.Data3
import Bellman.RightPilot.Arc24.LowFixed.Data4
import Bellman.RightPilot.Arc24.LowFixed.Data5
import Bellman.RightPilot.Arc24.LowFixed.Data6
import Bellman.RightPilot.Arc24.LowFixed.Data7
open Set Bellman.RightPilot.Refined
namespace Bellman.RightPilot.Arc24.LowFixed

theorem fixed_all {z M : ℝ} (lo : 207269/1000000 ≤ z) (hi : z ≤ 21/100)
    (hm : M ≤ 2126747/1000000) : ∀ g < 8, FixedAt z M g := by
  intro g hg
  interval_cases g
  · exact group0 lo hi hm
  · exact group1 lo hi hm
  · exact group2 lo hi hm
  · exact group3 lo hi hm
  · exact group4 lo hi hm
  · exact group5 lo hi hm
  · exact group6 lo hi hm
  · exact group7 lo hi hm

end Bellman.RightPilot.Arc24.LowFixed
