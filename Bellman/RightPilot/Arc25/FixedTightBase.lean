import Bellman.RightPilot.RefinedReplay
import Bellman.RightPilot.Arc25.SharedReduction

open Set Bellman.SO2 Bellman.RightPilot.Refined
namespace Bellman.RightPilot.Arc25.Fixed

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

theorem tight_pass {z M : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (r : Window) (hr : r.ok) (lo : (r.zl:ℝ) ≤ z) (hi : z ≤ (r.zh:ℝ))
    (g : ℕ) (w : S27.Gate) (t : ℚ) (hm : M ≤ (t:ℝ))
    (ha : w.alphabetCheck (alphabet g) = true) (he : w.masks = masks g)
    (hc : w.check r.box t = true) : FixedAt z M g := by
  have hb := Window.geometry hz hr lo hi
  exact ⟨_,_,_,hb.1,hm,ha,he,hc⟩

end Bellman.RightPilot.Arc25.Fixed
