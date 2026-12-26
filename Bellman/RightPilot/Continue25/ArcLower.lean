import Bellman.RightPilot.Continue25.Direct
import Bellman.RightPilot.Continue25.Reduction
import Bellman.RightPilot.Continue25.Profiles
import Bellman.RightPilot.Continue25.Caps

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25
open Arc25 Arc25.Gap

/-- Combine the calibration on the four order groups with the two
finite tests. The competitor in `Solves` may have arbitrary finite length. -/
theorem arc_of_gates {z : ℝ} (lo : 221/1000 ≤ z) (hi : z ≤ 237/1000)
    (prices : ∀ g < 8, Fixed.CapAt z (arcMass z) g)
    (moving : ∀ σ ∈ Icc (0:ℝ) (513/1000), ∃ w, ValidFor z σ (arcMass z) w) :
    Solves z (Atlas.arcPath z) (Atlas.arcLength z) := by
  have h0 : 21/100 ≤ z := by linarith only [lo]
  have h1 : z ≤ 119/500 := by linarith only [hi]
  obtain ⟨⟨a,b,c,d⟩,disk⟩ := profiles221 lo h1
  obtain ⟨hr,hc,_,he⟩ := Atlas.selected_upper (by linarith only [lo] : 87/500 ≤ z) h1
  exact solves h0 hi prices (direct h0 h1 ⟨a,b,c,d⟩ disk) moving _ hr hc he

end Bellman.RightPilot.Continue25
