import Bellman.RightPilot.Arc25.Regroup
import Bellman.RightPilot.Arc25.WideChord

namespace Bellman.RightPilot.Arc25.Gap

/-- Project all four groups onto their common 17 labels. Omitted marks
remain unrestricted, including both choices for each boundary tie. -/
def keep : ℕ := 4145069
def compactMasks : List ℕ := [
  0, 1, 4, 5, 8, 12, 13, 32,
  40, 44, 45, 128, 160, 168, 172, 173,
  256, 384, 416, 424, 428, 429, 941, 1965,
  4013, 8109, 16301, 65536, 81837, 131072, 196608, 212909,
  262144, 393216, 458752, 475053, 524288, 786432, 917504, 983040,
  999341, 1048576, 1572864, 1835008, 1966080, 2031616, 2047917]

def compactTable : List (ℕ × ℕ) := [
  (0,0), (1,1), (4,4), (5,5), (8,8),
  (12,12), (13,13), (16,0), (24,8), (28,12),
  (29,13), (32,32), (40,40), (44,44), (48,32),
  (56,40), (60,44), (61,45), (64,0), (65,1),
  (68,4), (69,5), (76,12), (77,13), (92,12),
  (93,13), (124,44), (125,45), (128,128), (160,160),
  (168,168), (172,172), (176,160), (184,168), (188,172),
  (189,173), (256,256), (384,384), (416,416), (424,424),
  (428,428), (429,429), (445,429), (941,941), (957,941),
  (2989,1965), (3005,1965), (7085,4013), (7101,4013), (8192,0),
  (8224,32), (8240,32), (8248,40), (8252,44), (8316,44),
  (8317,45), (8320,128), (8352,160), (8368,160), (8376,168),
  (8380,172), (8444,172), (8445,173), (8701,429), (9213,941),
  (11261,1965), (15357,4013), (23469,8109), (23485,8109), (31741,8109),
  (56237,16301), (56253,16301), (64509,16301), (65536,0), (130045,16301),
  (131072,65536), (187309,81837), (196608,65536), (524288,131072), (655360,196608),
  (711597,212909), (720896,196608), (1048576,262144), (1572864,393216), (1703936,458752),
  (1760173,475053), (1769472,458752), (2097152,524288), (3145728,786432), (3670016,917504),
  (3801088,983040), (3857325,999341), (3866624,983040), (4194304,0), (4324349,16301),
  (4325376,65536), (4455421,81837), (4849664,196608), (4979709,212909), (5898240,458752),
  (6028285,475053), (7995392,983040), (8125437,999341), (8388608,1048576), (10485760,1572864),
  (11534336,1835008), (12058624,1966080), (12189696,2031616), (12245933,2047917), (12255232,2031616),
  (16384000,2031616), (16514045,2047917)]

def compactCanon (x : ℕ) := min x (keep ^^^ x)
def projected (i j : Fin 23) := gapMask i j &&& keep

def WidePair (i j : Fin 23) : Prop :=
  i.val = 0 ∨ j.val = 22 ∨ i = j ∨ (1 ≤ i.val ∧ j.val ≤ 9) ∨
  (10 ≤ i.val ∧ j.val ≤ 13) ∨ (14 ≤ i.val ∧ j.val ≤ 21)

instance (i j : Fin 23) : Decidable (WidePair i j) := by
  unfold WidePair
  infer_instance

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem compact_groups :
    ∀ g ∈ [8,9,10,11], (∀ a : Fin 22, keep.testBit a.val = true →
      original a ∈ Refined.alphabet g) ∧
    ∀ m ∈ 0 :: Refined.masks g, m ∈ compactTable.map Prod.fst := by
  decide +kernel

theorem compact_data :
    ∀ p ∈ compactTable, p.2 < 2^22 ∧ compactCanon p.2 ∈ compactMasks ∧
      ∀ a : Fin 22, p.2.testBit a.val =
        (keep.testBit a.val && p.1.testBit (original a).val) := by
  decide +kernel

theorem compact_shapes :
    ∀ i j : Fin 23, i ≤ j → compactCanon (projected i j) ∈ compactMasks → WidePair i j := by
  decide +kernel

theorem compact_counts :
    compactMasks.length = 47 ∧
    ((List.finRange 23).flatMap fun i => (List.finRange 23).filter fun j =>
      decide (i ≤ j ∧ compactCanon (projected i j) ∈ compactMasks)).length = 130 := by
  decide +kernel

end Bellman.RightPilot.Arc25.Gap
