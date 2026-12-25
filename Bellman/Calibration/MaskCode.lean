import Bellman.Calibration.GapCuts
import Bellman.Calibration.WeightStates

noncomputable section
namespace Bellman.Calibration

def bits (s : Finset ℕ) : ℤ := ∑ i ∈ s, (2:ℤ)^i

theorem bits_lt {k : ℕ} {s : Finset ℕ} (h : s ⊆ Finset.range k) :
    bits s < 2^k := by
  have bound := Finset.sum_le_sum_of_subset_of_nonneg h
    (f := fun i => (2:ℤ)^i) (by intros; positivity)
  rw [binary_prefix_sum] at bound
  exact bound.trans_lt (sub_lt_self _ one_pos)

theorem bits_inj {k : ℕ} {s t : Finset ℕ} (hs : s ⊆ Finset.range k)
    (ht : t ⊆ Finset.range k) (eq : bits s = bits t) : s = t := by
  induction k generalizing s t with
  | zero => simp at hs ht; exact hs.trans ht.symm
  | succ k ih =>
    have sub (u : Finset ℕ) (hu : u ⊆ Finset.range (k+1)) : u.erase k ⊆ Finset.range k := by
      intro i hi
      obtain ⟨ne,h⟩ := Finset.mem_erase.mp hi
      have := Finset.mem_range.mp (hu h)
      exact Finset.mem_range.mpr (by omega)
    have dec (u : Finset ℕ) : bits u = bits (u.erase k) + if k ∈ u then 2^k else 0 := by
      by_cases h : k ∈ u
      · rw [if_pos h]
        exact (Finset.sum_erase_add _ _ h).symm
      · simp [h]
    have lo (u : Finset ℕ) : 0 ≤ bits u := by unfold bits; positivity
    have a := bits_lt (sub s hs)
    have b := bits_lt (sub t ht)
    have c := lo (s.erase k)
    have d := lo (t.erase k)
    rw [dec s,dec t] at eq
    have mem : k ∈ s ↔ k ∈ t := by
      by_cases h : k ∈ s <;> by_cases g : k ∈ t <;> simp only [h,g,if_true,if_false] at eq ⊢ <;> first | tauto | omega
    simp only [mem] at eq
    have er := ih (sub s hs) (sub t ht) (add_right_cancel eq)
    ext i
    by_cases hi : i = k
    · exact hi.symm ▸ mem
    · simpa [hi] using Finset.ext_iff.mp er i

/-- Normalization forgets only the choice of side, never a third mask. -/
def canonicalBits (k : ℕ) (s : Finset ℕ) :=
  min (bits s) (bits (Finset.range k \ s))

theorem canonicalBits_eq {k : ℕ} {s t : Finset ℕ} (hs : s ⊆ Finset.range k)
    (ht : t ⊆ Finset.range k) :
    canonicalBits k s = canonicalBits k t ↔ s = t ∨ s = Finset.range k \ t := by
  have inv (u : Finset ℕ) (hu : u ⊆ Finset.range k) :
      Finset.range k \ (Finset.range k \ u) = u := by
    ext i
    simp only [Finset.mem_sdiff]
    exact ⟨fun h => by tauto,fun h => ⟨hu h,fun e => e.2 h⟩⟩
  constructor
  · unfold canonicalBits
    intro e
    rcases min_choice (bits s) (bits (Finset.range k \ s)) with h|h <;>
      rcases min_choice (bits t) (bits (Finset.range k \ t)) with g|g <;> rw [h,g] at e
    · exact .inl (bits_inj hs ht e)
    · exact .inr (bits_inj hs Finset.sdiff_subset e)
    · have h' := congrArg (fun u => Finset.range k \ u) (bits_inj Finset.sdiff_subset ht e)
      dsimp only at h'
      rw [inv s hs] at h'
      exact .inr h'
    · have h' := congrArg (fun u => Finset.range k \ u)
        (bits_inj (k := k) Finset.sdiff_subset Finset.sdiff_subset e)
      dsimp only at h'
      rw [inv s hs,inv t ht] at h'
      exact .inl h'
  · rintro (rfl|rfl)
    · rfl
    · unfold canonicalBits
      rw [inv t ht,min_comm]

theorem canonicalBits_force {k : ℕ} {s t : Finset ℕ} (hs : s ⊆ Finset.range k)
    (ht : t ⊆ Finset.range k) (f : ℕ → ℂ) (bal : ∑ i ∈ Finset.range k, f i = 0)
    (e : canonicalBits k s = canonicalBits k t) :
    ‖∑ i ∈ s, f i‖ = ‖∑ i ∈ t, f i‖ := by
  rcases (canonicalBits_eq hs ht).mp e with rfl|rfl
  · rfl
  · have h := Finset.sum_sdiff ht (f := f)
    rw [bal] at h
    rw [eq_neg_of_add_eq_zero_left h,norm_neg]

theorem canonicalBits_zero {k : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range k) :
    canonicalBits k s = 0 ↔ s = ∅ ∨ s = Finset.range k := by
  have he : canonicalBits k ∅ = 0 := by
    have h : 0 ≤ bits (Finset.range k) := by unfold bits; positivity
    simp [canonicalBits,show bits ∅ = 0 by simp [bits],min_eq_left h]
  simpa only [he,Finset.sdiff_empty] using canonicalBits_eq hs (Finset.empty_subset _)

end Bellman.Calibration
