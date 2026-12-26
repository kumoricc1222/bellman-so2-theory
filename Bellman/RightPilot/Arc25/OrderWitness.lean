import Bellman.RightPilot.Arc25.OrderWitnessData

/-! Reverse direction for the finite S25 order certificate. Each historical
mask has a concrete successful walk and a specified prefix. -/
namespace Bellman.RightPilot.Arc25.Order

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem witnesses_cover :
    ∀ m ∈ historicalMasks, ∃ w ∈ witnesses, w.1 = m := by
  decide +kernel

private theorem witnesses_valid :
    ∀ w ∈ witnesses,
      run (0, false) w.2.2.1 = some w.2.1 ∧
      run (0, false) (w.2.2.1 ++ w.2.2.2) = some (full, true) ∧
      w.2.1.1 ≠ 0 ∧ w.2.1.1 ≠ full ∧ canon w.2.1.1 = w.1 := by
  decide +kernel

/-- Every historical mask occurs on a successful walk, at a nontrivial prefix. -/
theorem historical_mask_witness (m : Nat) (hm : m ∈ historicalMasks) :
    ∃ xs ys s, run (0, false) xs = some s ∧
      run (0, false) (xs ++ ys) = some (full, true) ∧
      s.1 ≠ 0 ∧ s.1 ≠ full ∧ canon s.1 = m := by
  obtain ⟨w, hw, he⟩ := witnesses_cover m hm
  obtain ⟨ha, hb, hc, hd, he'⟩ := witnesses_valid w hw
  exact ⟨w.2.2.1, w.2.2.2, w.2.1, ha, hb, hc, hd, he'.trans he⟩

end Bellman.RightPilot.Arc25.Order
