import Bellman.RightPilot.Arc25.WideData

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25.Gap

theorem wide_of_refined {g : ℕ} (hg : g ∈ [8,9,10,11])
    {i j : Fin 23} (hij : i ≤ j) {m : ℕ} (hm : m ∈ 0 :: Refined.masks g)
    (rev : Bool) (he : ∀ a : Fin 22, original a ∈ Refined.alphabet g →
       (m.testBit (original a).val = true ↔
         oriented rev (i.val ≤ a.val ∧ a.val < j.val))) : WidePair i j := by
  obtain ⟨hk,ht⟩ := compact_groups g hg
  obtain ⟨⟨x,b⟩,hp,rfl⟩ := List.mem_map.mp (ht m hm)
  obtain ⟨hb,hc,hbits⟩ := compact_data _ hp
  have hkeep : keep < 2^22 := by decide
  have eq : b = if rev then keep ^^^ projected i j else projected i j := by
    apply Nat.eq_of_testBit_eq
    intro n
    by_cases hn : n < 22
    · let a : Fin 22 := ⟨n,hn⟩
      have hbit : b.testBit n = (keep.testBit n && x.testBit (original a).val) := hbits a
      rw [hbit]
      by_cases h : keep.testBit n = true
      · have ha : x.testBit (original a).val = true ↔
            oriented rev (i.val ≤ n ∧ n < j.val) := he a (hk a h)
        cases rev <;> apply Bool.eq_iff_iff.mpr <;>
          simp [projected,Nat.testBit_xor,Nat.testBit_and,gap_bit hij,h,ha,oriented] at ha ⊢ <;> omega
      · cases rev <;> simp [projected,Nat.testBit_xor,Nat.testBit_and,h]
    · have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hn)
      have h0 := Nat.testBit_lt_two_pow (hb.trans_le hu)
      have h1 := Nat.testBit_lt_two_pow (hkeep.trans_le hu)
      cases rev <;> simp [projected,Nat.testBit_xor,Nat.testBit_and,h0,h1]
  apply compact_shapes i j hij
  have hc' : compactCanon b ∈ compactMasks := hc
  rw [eq] at hc'
  cases rev
  · exact hc'
  · simpa only [if_true,compactCanon,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,min_comm] using hc'

theorem wide_chord {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (h : z ≤ 1/4)
    (hs : 0 ≤ s z) (hr : r z ≤ 1/4) (hl : 0 ≤ lam z) (b : Bounds z)
    {i j : Fin 23} (hij : i ≤ j) (hp : WidePair i j)
    {v w : ℂ} (hv : Encloses z i v) (hw : Encloses z j w) : ‖w-v‖ ≤ 1 := by
  have first {k : Fin 23} {x : ℂ} (hk : 1 ≤ k.val) (hu : k.val ≤ 8)
      (hx : Encloses z k x) : firstWindow z x := by
    unfold Encloses at hx
    split_ifs at hx <;> first | exact hx | omega
  have last {k : Fin 23} {x : ℂ} (hk : 14 ≤ k.val) (hu : k.val ≤ 21)
      (hx : Encloses z k x) : lastWindow z x := by
    unfold Encloses at hx
    split_ifs at hx <;> first | exact hx | omega
  have mid {k : Fin 23} {x : ℂ} (hk : 10 ≤ k.val) (hu : k.val ≤ 13)
      (hx : Encloses z k x) : x = direction (B z - P z) := by
    unfold Encloses at hx
    split_ifs at hx <;> first | exact hx | omega
  have same {c : ℂ} (ha : ‖v-c‖ ≤ 1/2) (hb : ‖w-c‖ ≤ 1/2) : ‖w-v‖ ≤ 1 := by
    rw [show w-v = (w-c)-(v-c) by abel]
    exact (norm_sub_le _ _).trans (by linarith only [ha,hb])
  rcases hp with p|p|p|p|p|p
  · exact b.chord ⟨hij,.inl p⟩ hv hw
  · exact b.chord ⟨hij,.inr (.inl p)⟩ hv hw
  · subst j
    exact b.diameter hv hw
  · by_cases e : i = j
    · subst j
      exact b.diameter hv hw
    have h1 := first p.1 (by omega) hv
    by_cases f : j.val ≤ 8
    · exact same (b.first _ h1).2 (b.first _ (first (by omega) f hw)).2
    have h2 : w = afterQ z := by
      unfold Encloses at hw
      split_ifs at hw <;> first | exact hw | omega
    rw [h2]
    exact first_to_post hz h hs hr hl b h1
  · rw [mid p.1 (by omega) hv,mid (by omega) p.2 hw,sub_self,norm_zero]
    norm_num
  · exact same (b.last _ (last p.1 (by omega) hv)).2 (b.last _ (last (by omega) p.2 hw)).2

end Bellman.RightPilot.Arc25.Gap
