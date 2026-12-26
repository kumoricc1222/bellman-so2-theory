import Bellman.RightPilot.Arc25.PrefixSum
import Bellman.RightPilot.Arc25.OrderMasks
import Bellman.RightPilot.Arc25.CyclicPrefix

namespace Bellman.RightPilot.Arc25.Gap

/-- The zero-based mark occupied by each fixed atom. -/
def atomMark : Fin 6 → Fin 22 := ![0,8,9,13,16,21]

/-- The open gap between consecutive marks containing a moving source. -/
def gapSlice (i j : Fin 23) (p q g x : ℕ) : Prop :=
  (i.val < g ∨ i.val = g ∧ p ≤ x) ∧
  (g < j.val ∨ g = j.val ∧ x < q)

def oriented (rev : Bool) (p : Prop) : Prop := if rev then ¬ p else p

/-- The source membership at one time, written independently for marks and
moving sources. Within a boundary gap this is a suffix or prefix, and in a
single gap it is an interval. The reverse orientation takes its complement. -/
def MarkedCut {k : ℕ} (σ : Fin 22 → ℕ) (τ : Visit k) (n : ℕ)
    (i j : Fin 23) (p q : ℕ) (rev : Bool) : Prop :=
  (∀ a, σ a ≤ n ↔ oriented rev (i.val ≤ a.val ∧ a.val < j.val)) ∧
  ∀ d x h, τ (.inr (d,x,h)) ≤ n ↔ oriented rev (gapSlice i j p q (gapPos d h) x.val)

/-- A successful finite order walk certifies the canonical mark mask. The
geometric source-membership assertion remains a separate hypothesis. -/
def CertifiedPair (i j : Fin 23) : Prop :=
  ∃ (xs ys : List (Fin 22)) (st : Order.State),
    Order.run (0,false) (xs ++ ys) = some (Order.full,true) ∧
    Order.run (0,false) xs = some st ∧ Order.canon st.1 = canonicalGapMask i j

theorem allowed_of_certified {i j : Fin 23} (h : CertifiedPair i j) : AllowedPair i j := by
  obtain ⟨xs,ys,st,hr,hs,he⟩ := h
  have hm := Order.prefix_mask hr hs
  change canonicalGapMask i j ∈ 0 :: historicalMasks
  rw [← he]
  rcases hm with hm|hm|hm
  · rw [hm]
    decide +kernel
  · rw [hm]
    decide +kernel
  · exact List.mem_cons_of_mem _ hm

private theorem slice_iff {k : ℕ} {i j : Fin 23} {p q g x : ℕ}
    (hij : i ≤ j) (hx : x < k+1) :
    (x < takeCount k j q g ∧ ¬ x < takeCount k i p g) ↔ gapSlice i j p q g x := by
  unfold takeCount gapSlice
  split_ifs <;> omega

private theorem atomMark_pos (a : Fin 6) : (atomMark a).val + 1 = atomPos a := by
  fin_cases a <;> decide

/-- The independent marked membership description implies the exact finite
source block condition used by `block_cut`. -/
theorem blockAt_of_marked {k n : ℕ} {σ : Fin 22 → ℕ} {τ : Visit k}
    (ha : ∀ a, τ (.inl a) = σ (atomMark a))
    {i j : Fin 23} {p q : ℕ} {rev : Bool} (hij : i ≤ j)
    (hp : p ≤ k+1) (hq : q ≤ k+1) (he : i = j → p ≤ q)
    (hc : CertifiedPair i j) (hs : MarkedCut σ τ n i j p q rev) : BlockAt τ n := by
  classical
  refine ⟨i,j,p,q,hij,allowed_of_certified hc,hp,hq,he,?_⟩
  have hm (t : MeshSource 6 2 k) :
      (t ∈ before k j q ∧ t ∉ before k i p) ↔
      match t with
      | .inl a => i.val ≤ (atomMark a).val ∧ (atomMark a).val < j.val
      | .inr (d,x,h) => gapSlice i j p q (gapPos d h) x.val := by
    rcases t with a|⟨d,x,h⟩
    · simp only [before,Finset.mem_filter,Finset.mem_univ,true_and]
      have := atomMark_pos a
      omega
    · simp only [before,Finset.mem_filter,Finset.mem_univ,true_and]
      exact slice_iff hij x.isLt
  have hv (t : MeshSource 6 2 k) : τ t ≤ n ↔ oriented rev
      (t ∈ before k j q ∧ t ∉ before k i p) := by
    rw [hm]
    rcases t with a|⟨d,x,h⟩
    · rw [ha]
      exact hs.1 (atomMark a)
    · exact hs.2 d x h
  cases rev with
  | false => exact Or.inl hv
  | true => exact Or.inr hv

/-- Marked cuts for every chronological time give the hypothesis of
`block_lower`. This statement makes no claim that a given path admits them. -/
theorem blocks_of_marked {k : ℕ} {σ : Fin 22 → ℕ} {τ : Visit k} {N : ℕ}
    (ha : ∀ a, τ (.inl a) = σ (atomMark a))
    (hc : ∀ n < N, ∃ (i j : Fin 23) (p q : ℕ) (rev : Bool),
      i ≤ j ∧ p ≤ k+1 ∧ q ≤ k+1 ∧ (i = j → p ≤ q) ∧ CertifiedPair i j ∧
      MarkedCut σ τ n i j p q rev) : ∀ n < N, BlockAt τ n := by
  intro n hn
  obtain ⟨i,j,p,q,rev,hij,hp,hq,he,hc,hs⟩ := hc n hn
  exact blockAt_of_marked ha hij hp hq he hc hs

/-- Ranks leave `k+1` interior slots in each moving gap. -/
def markRank (k : ℕ) (a : Fin 22) := (a.val+1)*(k+2)

def sourceRank (k : ℕ) : MeshSource 6 2 k → ℕ
  | .inl a => atomPos a*(k+2)
  | .inr (d,n,j) => gapPos d j*(k+2)+n.val+1

def rankGap (k a : ℕ) (ha : a ≤ 22*(k+2)) : Fin 23 :=
  ⟨a/(k+2), by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < k+2)).2
    omega⟩

theorem markRank_between {k a b : ℕ} (ha : a ≤ 22*(k+2)) (hb : b ≤ 22*(k+2))
    (x : Fin 22) :
    a < markRank k x ∧ markRank k x ≤ b ↔
      (rankGap k a ha).val ≤ x.val ∧ x.val < (rankGap k b hb).val := by
  have h₁ : x.val+1 ≤ a/(k+2) ↔ (x.val+1)*(k+2) ≤ a :=
    Nat.le_div_iff_mul_le (by omega)
  have h₂ : x.val+1 ≤ b/(k+2) ↔ (x.val+1)*(k+2) ≤ b :=
    Nat.le_div_iff_mul_le (by omega)
  change a < (x.val+1)*(k+2) ∧ (x.val+1)*(k+2) ≤ b ↔
    a/(k+2) ≤ x.val ∧ x.val < b/(k+2)
  omega

theorem sourceRank_atom (k : ℕ) (a : Fin 6) :
    sourceRank k (.inl a) = markRank k (atomMark a) := by
  simp only [sourceRank,markRank,atomMark_pos]

/-- Fixed atom visits agree with their marked times. Moving visits are
constrained separately by `MarkedCut` or the rank-cut hypothesis. -/
def MarkTimesAgree {k : ℕ} (σ : Fin 22 → ℕ) (τ : Visit k) : Prop :=
  ∀ a, τ (.inl a) = σ (atomMark a)

private theorem moving_rank_iff (a g x D : ℕ) (hD : 0 < D) (hx : x+1 < D) :
    g*D+x+1 ≤ a ↔ g < a/D ∨ g = a/D ∧ x < a%D := by
  have hm := Nat.mod_lt a hD
  have he := Nat.mod_add_div a D
  rw [Nat.mul_comm D (a/D)] at he
  rcases lt_trichotomy g (a/D) with h|h|h
  · have hh := Nat.mul_le_mul_right D (show g+1 ≤ a/D by omega)
    simp only [Nat.add_mul,one_mul] at hh
    omega
  · subst g
    omega
  · have hh := Nat.mul_le_mul_right D (show a/D+1 ≤ g by omega)
    simp only [Nat.add_mul,one_mul] at hh
    omega

/-- The rank cut is exactly the prefix represented by a gap and its mesh
count. This includes the cut at the final mark. -/
theorem rank_before_iff (k a : ℕ) (ha : a ≤ 22*(k+2)) (t : MeshSource 6 2 k) :
    t ∈ before k (rankGap k a ha) (a%(k+2)) ↔ sourceRank k t ≤ a := by
  classical
  rcases t with x|⟨d,n,j⟩
  · simp only [before,Finset.mem_filter,Finset.mem_univ,true_and,sourceRank,rankGap]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < k+2))
  · simp only [before,Finset.mem_filter,Finset.mem_univ,true_and,sourceRank]
    rw [moving_rank_iff a (gapPos d j) n.val (k+2) (by omega) (by omega)]
    change (n.val < (if gapPos d j < a/(k+2) then k+1 else
      if gapPos d j = a/(k+2) then a%(k+2) else 0)) ↔ _
    split_ifs <;> omega

/-- A rank interval or its complement gives a block cut once the corresponding
canonical mark mask has been certified. No geometric order is inferred here. -/
theorem blockAt_of_rank {k n a b : ℕ} {τ : Visit k} (hab : a ≤ b)
    (hb : b ≤ 22*(k+2)) (rev : Bool)
    (hc : CertifiedPair (rankGap k a (hab.trans hb)) (rankGap k b hb))
    (ht : ∀ t, τ t ≤ n ↔ oriented rev (a < sourceRank k t ∧ sourceRank k t ≤ b)) :
    BlockAt τ n := by
  classical
  let i := rankGap k a (hab.trans hb)
  let j := rankGap k b hb
  have hij : i ≤ j := Nat.div_le_div_right hab
  have hp : a%(k+2) ≤ k+1 := by have := Nat.mod_lt a (by omega : 0 < k+2); omega
  have hq : b%(k+2) ≤ k+1 := by have := Nat.mod_lt b (by omega : 0 < k+2); omega
  have he : i = j → a%(k+2) ≤ b%(k+2) := by
    intro h
    have hh : a/(k+2) = b/(k+2) := congrArg Fin.val h
    have h₁ := Nat.mod_add_div a (k+2)
    have h₂ := Nat.mod_add_div b (k+2)
    rw [hh] at h₁
    omega
  have hmem (t : MeshSource 6 2 k) :
      (t ∈ before k j (b%(k+2)) ∧ t ∉ before k i (a%(k+2))) ↔
        (a < sourceRank k t ∧ sourceRank k t ≤ b) := by
    dsimp only [i,j]
    rw [rank_before_iff,rank_before_iff]
    omega
  refine ⟨i,j,a%(k+2),b%(k+2),hij,allowed_of_certified hc,hp,hq,he,?_⟩
  cases rev with
  | false =>
    left
    intro t
    simpa only [oriented,Bool.false_eq_true,if_false,hmem] using ht t
  | true =>
    right
    intro t
    simpa only [oriented,if_true,hmem] using ht t

end Bellman.RightPilot.Arc25.Gap
