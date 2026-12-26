import Bellman.RightPilot.Arc25.MarkAngles
import Bellman.RightPilot.Arc25.MarkedBlocks
import Bellman.RightPilot.Arc25.OrderWitness

open Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap

def original (a : Fin 22) : Fin 25 := Refined.atPos (keptIndex a)

/-- The first column uses the old 25 forest labels. The second uses
the 22 angular positions. Zero is explicitly included. -/
def regroup : List (ℕ × ℕ) := [
  (0, 0), (1, 1), (4, 4), (8, 8), (12, 12),
  (16, 16), (24, 24), (28, 28), (32, 32), (48, 48),
  (56, 56), (60, 60), (64, 2), (65, 3), (68, 6),
  (69, 7), (76, 14), (77, 15), (92, 30), (93, 31),
  (124, 62), (125, 63), (8317, 127), (8445, 255), (8701, 511),
  (9213, 1023), (11261, 2047), (15357, 4095), (31741, 8191), (64509, 16383),
  (130045, 32767), (131072, 65536), (524288, 131072), (655360, 196608), (1048576, 262144),
  (1572864, 393216), (1703936, 458752), (2097152, 524288), (3145728, 786432), (3670016, 917504),
  (3801088, 983040), (4194304, 32768), (4324349, 65535), (4325376, 98304), (4455421, 131071),
  (4849664, 229376), (4979709, 262143), (5898240, 491520), (6028285, 524287), (7995392, 1015808),
  (8125437, 1048575), (8388608, 1048576), (10485760, 1572864), (11534336, 1835008), (12058624, 1966080),
  (12189696, 2031616), (16384000, 2064384), (16514045, 2097151)]

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem regroup_data :
    regroup.map Prod.fst = 0 :: Refined.masks 11 ∧
    (∀ a : Fin 22, original a ∈ Refined.alphabet 11) ∧
    (∀ p ∈ regroup, p.2 < 2^22 ∧
      Order.canon p.2 ∈ 0 :: historicalMasks ∧
      ∀ a : Fin 22, p.1.testBit (original a).val = p.2.testBit a.val) ∧
    (∀ b ∈ 0 :: historicalMasks, b ∈ regroup.map (fun p => Order.canon p.2)) := by
  decide +kernel

theorem gap_bit {i j : Fin 23} (h : i ≤ j) (n : ℕ) :
    (gapMask i j).testBit n = decide (i.val ≤ n ∧ n < j.val) := by
  change ((2^j.val-1 : ℕ) ^^^ (2^i.val-1)).testBit n = _
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
  by_cases hi : n < i.val
  · simp [hi,show n < j.val by omega,not_le.mpr hi]
  · simp [hi,le_of_not_gt hi]

private theorem bits_ext {b : ℕ} (hb : b < 2^22) {i j : Fin 23} (h : i ≤ j)
    (rev : Bool) (he : ∀ a : Fin 22, b.testBit a.val = true ↔
      oriented rev (i.val ≤ a.val ∧ a.val < j.val)) :
    Order.canon b = canonicalGapMask i j := by
  have eq : b = if rev then Order.full ^^^ gapMask i j else gapMask i j := by
    apply Nat.eq_of_testBit_eq
    intro n
    have hu : Order.full.testBit n = decide (n < 22) := Nat.testBit_two_pow_sub_one _ _
    by_cases hn : n < 22
    · have ha : b.testBit n = true ↔ oriented rev (i.val ≤ n ∧ n < j.val) :=
        he ⟨n,hn⟩
      cases rev <;> apply Bool.eq_iff_iff.mpr <;> rw [ha] <;>
        simp [Nat.testBit_xor,gap_bit h,hu,hn,oriented] <;> omega
    · have ht := Nat.testBit_lt_two_pow
        (hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hn)))
      cases rev <;> simp [Nat.testBit_xor,gap_bit h,hu,hn,ht,show ¬ n < j.val by omega]
  rw [eq]
  cases rev
  · rfl
  · change min (Order.full ^^^ gapMask i j)
      (Order.full ^^^ (Order.full ^^^ gapMask i j)) = _
    rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,min_comm]
    rfl

def RefinedCuts (visit : Fin 25 → ℕ) : Prop :=
  ∀ n : ℕ, ∃ mask, (mask ∈ Refined.masks 11 ∨ mask = 0) ∧ ∃ flip : Bool,
    ∀ i ∈ Refined.alphabet 11, (mask.testBit (i : Fin 25).val = true ↔
      if flip then n < visit i else visit i ≤ n)

/-- The existing group-11 predicate suffices at a physical cut, without
any extra restriction on which tied order was used for the 22-mark replay. -/
theorem allowed_of_refined {visit : Fin 25 → ℕ} (hc : RefinedCuts visit)
    {n : ℕ} {i j : Fin 23} (hij : i ≤ j) (rev : Bool)
    (hm : ∀ a : Fin 22, visit (original a) ≤ n ↔ oriented rev
      (i.val ≤ a.val ∧ a.val < j.val)) : AllowedPair i j := by
  obtain ⟨mask,hmask,flip,hf⟩ := hc n
  obtain ⟨he,ha,hdata,_⟩ := regroup_data
  have hg : mask ∈ regroup.map Prod.fst := by rw [he,List.mem_cons]; exact hmask.symm
  obtain ⟨⟨m,b⟩,hp,rfl⟩ := List.mem_map.mp hg
  obtain ⟨hb,hh,hbits⟩ := hdata _ hp
  have hc' (a : Fin 22) : b.testBit a.val = true ↔
      oriented (flip ^^ rev) (i.val ≤ a.val ∧ a.val < j.val) := by
    rw [← hbits a,hf _ (ha a)]
    have ht := hm a
    cases flip <;> cases rev <;> simp [oriented] at ht ⊢ <;> omega
  change canonicalGapMask i j ∈ 0 :: historicalMasks
  rw [← bits_ext hb hij _ hc']
  exact hh

theorem certified_of_allowed {i j : Fin 23} (h : AllowedPair i j) : CertifiedPair i j := by
  rcases List.mem_cons.mp h with he|he
  · obtain ⟨xs,ys,t,_,ho,_⟩ := Order.historical_mask_witness 1 (by decide)
    exact ⟨[],xs++ys,(0,false),ho,rfl,he.symm⟩
  · obtain ⟨xs,ys,t,hpre,ho,_,_,heq⟩ := Order.historical_mask_witness _ he
    exact ⟨xs,ys,t,ho,hpre,heq⟩

end Bellman.RightPilot.Arc25.Gap
