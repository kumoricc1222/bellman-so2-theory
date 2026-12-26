import Bellman.RightPilot.Continue25.Caps
import Bellman.RightPilot.Continue25.MassSlope
import Bellman.RightPilot.Continue25.ContactPoint

open Set Bellman.SO2
namespace Bellman.RightPilot.Continue25.Contact

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Only the rows strictly to the left of the first original price
matter here. Coverage at their right endpoints is proved separately. -/
theorem first_fixed :
    ∀ g : Fin 8, ∀ r ∈ Fixed.cuts g.val, r.1 < 1707/8000 → 424807/200000 ≤ r.2.2 := by
  decide +kernel

theorem first_sweep :
    ∀ i : Fin 90, (rows i).Z.lo < 1707/8000 →
      424807/200000 ≤ (rows i).weightSum := by
  decide +kernel

theorem first_gates {z : ℝ} (lo : 213/1000 ≤ z) (hi : z < 1707/8000) :
    (∀ g < 8, Fixed.CapAt z (arcMass z) g) ∧
    (∀ i : Fin 90, (rows i).Z.Contains z → arcMass z ≤ (rows i).weightSum) := by
  have h0 : 21/100 ≤ z := by linarith only [lo]
  have h1 : z ≤ 237/1000 := by linarith only [hi]
  have hm : arcMass z ≤ 424807/200000 :=
    (Continue25.mass_strictAntiOn.antitoneOn
      (show (213/1000:ℝ) ∈ Icc (21/100:ℝ) (237/1000) from ⟨by norm_num,by norm_num⟩)
      ⟨h0,h1⟩ lo).trans contact_price.le
  have early {v : ℚ} (hv : (v:ℝ) ≤ z) : v < 1707/8000 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact hv.trans_lt hi
  have enough {v : ℚ} (hv : 424807/200000 ≤ v) : arcMass z ≤ (v:ℝ) :=
    hm.trans (by
      have h := (Rat.cast_le (K := ℝ)).mpr hv
      push_cast at h
      exact h)
  constructor
  · intro g hg r hr h _
    exact enough (first_fixed ⟨g,hg⟩ r hr (early h))
  · exact fun i h => enough (first_sweep i (early h.1))

end Bellman.RightPilot.Continue25.Contact
