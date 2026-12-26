import Mathlib.Data.List.FinRange

/-! Finite mask calculation for the 22-mark S25 gap table.

The 57 masks are the sorted canonical prefix masks of the historical
`extra22_1` group in `lower_z_refined_order_partition_2026-10-20.json`.
Their source SHA-256 is
`8fc458eedb956cbf8dc1e441c6090e3215ba01a9faed95e2f7d0bd9b110d8d1d`.
The exploration script reconstructs these masks from the stored orders.
The results here concern precisely this finite list. Geometric completeness
of the visit orders remains a separate obligation.
-/
namespace Bellman.RightPilot.Arc25

def historicalMasks : List ℕ := [1, 2, 3, 4, 6, 7, 8, 12, 14, 15, 16, 24, 28, 30, 31, 32, 48, 56, 60, 62, 63, 127, 255, 511, 1023, 2047, 4095, 8191, 16383, 32767, 32768, 65535, 65536, 98304, 131071, 131072, 196608, 229376, 262143, 262144, 393216, 458752, 491520, 524287, 524288, 786432, 917504, 983040, 1015808, 1048575, 1048576, 1572864, 1835008, 1966080, 2031616, 2064384, 2097151]

def gapMask (i j : Fin 23) : ℕ :=
  Nat.xor (2 ^ j.val - 1) (2 ^ i.val - 1)

def canonicalGapMask (i j : Fin 23) : ℕ :=
  min (gapMask i j) (Nat.xor (2 ^ 22 - 1) (gapMask i j))

/-- The interval of marks between the two gaps, up to complementation. -/
def AllowedPair (i j : Fin 23) : Prop :=
  canonicalGapMask i j ∈ 0 :: historicalMasks

instance (i j : Fin 23) : Decidable (AllowedPair i j) :=
  inferInstanceAs (Decidable (canonicalGapMask i j ∈ 0 :: historicalMasks))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem historicalMasks_count : historicalMasks.length = 57 ∧ historicalMasks.Nodup := by
  decide +kernel

/-- Classification of the explicitly supplied masks, for ordered cuts. -/
theorem allowedPair_iff (i j : Fin 23) (h : i ≤ j) :
    AllowedPair i j ↔
      i = 0 ∨ j = 22 ∨ i = j ∨ (1 ≤ i ∧ j ≤ 6) ∨ (15 ≤ i ∧ j ≤ 21) := by
  have h' : ∀ a b : Fin 23, a ≤ b →
      (AllowedPair a b ↔
        a = 0 ∨ b = 22 ∨ a = b ∨ (1 ≤ a ∧ b ≤ 6) ∨ (15 ≤ a ∧ b ≤ 21)) := by
    decide +kernel
  exact h' i j h

def allowedPairs : List (Fin 23 × Fin 23) :=
  (List.finRange 23).flatMap fun i =>
    ((List.finRange 23).filter fun j => decide (i ≤ j) && decide (AllowedPair i j)).map
      fun j => (i,j)

theorem allowedPairs_counts :
    allowedPairs.length = 102 ∧
    (allowedPairs.filter (fun ij => ij.1 == 0 || ij.2 == 22)).length = 45 ∧
    (allowedPairs.filter (fun ij => ij.1 != 0 && ij.2 != 22)).length = 57 := by
  decide +kernel

end Bellman.RightPilot.Arc25
