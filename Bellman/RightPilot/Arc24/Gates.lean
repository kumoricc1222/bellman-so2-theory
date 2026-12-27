import Bellman.RightPilot.Arc24.MassPoint
import Bellman.RightPilot.Arc24.Upper

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Arc24.Joined
open Continue25

/-- The fixed rows and the moving-edge weights work for any mass below
their ceilings. Only the price comparison is branch-specific. -/
theorem prices {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ Contact.threshold) :
    (∀ g < 8, Fixed.CapAt z (mass z) g) ∧
    (∀ i : Fin 90, (rows i).Z.Contains z → mass z ≤ (rows i).weightSum) := by
  have hlt := hi.trans_lt Contact.threshold_spec.1.2
  have hm := MassCap.price (z := z) ⟨lo,hlt.le⟩
  have early {v : ℚ} (hv : (v:ℝ) ≤ z) : v < 1707/8000 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact hv.trans_lt hlt
  have enough {v : ℚ} (hv : 424807/200000 ≤ v) : mass z ≤ (v:ℝ) :=
    hm.trans (by
      have h := (Rat.cast_le (K := ℝ)).mpr hv
      push_cast at h
      exact h)
  constructor
  · intro g hg row hr h _
    exact enough (Contact.first_fixed ⟨g,hg⟩ row hr (early h))
  · exact fun i h => enough (Contact.first_sweep i (early h.1))

theorem moving {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ Contact.threshold) :
    ∀ σ ∈ Icc (0:ℝ) (513/1000), ∃ w, ValidFor z σ (mass z) w := by
  have h : z ≤ 237/1000 := by linarith only [hi,Contact.threshold_spec.1.2]
  intro σ hσ
  obtain ⟨i,hw⟩ := sweep_valid_sum lo h hσ.1 hσ.2 (prices lo hi).2
  exact ⟨_,hw⟩

/-- The four direct groups are the remaining lower-bound obligation on
this subinterval. No reduction of the competing curves is assumed. -/
theorem solves_of_direct {z : ℝ} (lo : 21/100 ≤ z) (hi : z ≤ Contact.threshold)
    (last : ∀ g ∈ [8,9,10,11], Refined.DirectAt z (mass z) g) :
    Solves z (candidate z).toContinuousMap (value z) := by
  have hz : z ∈ geometric := ⟨by linarith only [lo],hi⟩
  have h : z ≤ 237/1000 := by linarith only [hi,Contact.threshold_spec.1.2]
  exact Continue25.solves lo h (prices lo hi).1 last (moving lo hi) _
    (candidate_rectifiable hz) (candidate_escapes hz) (candidate_real_length hz)

end Bellman.RightPilot.Arc24.Joined
