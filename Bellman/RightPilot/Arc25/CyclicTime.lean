import Bellman.SO2.MarkedChronology

open Bellman.SO2
namespace Bellman.RightPilot.Arc25

variable {α : Type*}

/-- A single interior block has the opposite color from the two ends.
Any of the three lists may be empty. -/
def Strip (P : α → Prop) (xs : List α) : Prop :=
  ∃ l m r, xs = l ++ (m ++ r) ∧
    (∀ x ∈ l, P x) ∧ (∀ x ∈ m, ¬ P x) ∧ (∀ x ∈ r, P x)

private theorem timed_strip {xs ys : List α} (h : EndRemoval xs ys)
    (time : α → ℕ) (n : ℕ) (hs : ys.Pairwise (fun x y => time x ≤ time y)) :
    Strip (fun x => time x ≤ n) xs := by
  induction h with
  | nil => exact ⟨[],[],[],rfl,by simp⟩
  | @front a xs ys h ih =>
    by_cases ha : time a ≤ n
    · obtain ⟨l,m,r,rfl,hl,hm,hr⟩ := ih hs.of_cons
      exact ⟨a::l,m,r,rfl,List.forall_mem_cons.mpr ⟨ha,hl⟩,hm,hr⟩
    · refine ⟨[],a::xs,[],by simp,by simp,?_,by simp⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ha
      · exact fun he => ha ((List.rel_of_pairwise_cons hs (h.perm.mem_iff.mpr hx)).trans he)
  | @back a xs ys h ih =>
    by_cases ha : time a ≤ n
    · obtain ⟨l,m,r,rfl,hl,hm,hr⟩ := ih hs.of_cons
      exact ⟨l,m,r++[a],by simp,hl,hm,List.forall_mem_append.mpr ⟨hr,by simp [ha]⟩⟩
    · refine ⟨[],xs++[a],[],by simp,by simp,?_,by simp⟩
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact fun he => ha ((List.rel_of_pairwise_cons hs (h.perm.mem_iff.mpr hx)).trans he)
      · simpa only [List.mem_singleton.mp hx] using ha

private theorem rotate_strip {P : α → Prop} {xs ys : List α} (h : Strip P (xs++ys)) :
    Strip P (ys++xs) ∨ Strip (fun x => ¬P x) (ys++xs) := by
  obtain ⟨l,m,r,he,hl,hm,hr⟩ := h
  rcases List.append_eq_append_iff.mp he with ⟨u,rfl,rfl⟩|⟨u,rfl,hu⟩
  · rw [List.forall_mem_append] at hl
    exact .inl ⟨u,m,r++xs,by simp,hl.2,hm,List.forall_mem_append.mpr ⟨hr,hl.1⟩⟩
  · rcases List.append_eq_append_iff.mp hu.symm with ⟨v,rfl,rfl⟩|⟨v,rfl,rfl⟩
    · rw [List.forall_mem_append] at hm
      exact .inr ⟨v,r++l,u,by simp,hm.2,by simpa using
        (List.forall_mem_append.mpr ⟨hr,hl⟩ : ∀ x ∈ r++l, P x),hm.1⟩
    · rw [List.forall_mem_append] at hr
      exact .inl ⟨ys++l,m,v,by simp,List.forall_mem_append.mpr ⟨hr.2,hl⟩,hm,hr.1⟩

theorem cyclic_time_strip {xs ys : List α} (h : CyclicEndRemoval xs ys)
    (time : α → ℕ) (n : ℕ) (hs : ys.Pairwise (fun x y => time x ≤ time y)) :
    Strip (fun x => time x ≤ n) xs ∨ Strip (fun x => ¬ time x ≤ n) xs := by
  obtain ⟨l,r,a,rest,rfl,rfl,h⟩ := h
  apply rotate_strip (xs := a::r) (ys := l)
  exact timed_strip (.front a h) time n hs

private def topRank (rank : α → ℕ) : List α → ℕ
  | [] => 0
  | x::xs => max (rank x) (topRank rank xs)

private theorem rank_le_top (rank : α → ℕ) {xs : List α} {x : α} (hx : x ∈ xs) :
    rank x ≤ topRank rank xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [topRank]
    rcases List.mem_cons.mp hx with rfl|hx
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hx)

private theorem top_le (rank : α → ℕ) {xs : List α} {b : ℕ}
    (h : ∀ x ∈ xs, rank x ≤ b) : topRank rank xs ≤ b := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact max_le (h _ (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem rank_strip {P : α → Prop} {xs : List α} {rank : α → ℕ} {L : ℕ}
    (hr : ∀ x, 0 < rank x ∧ rank x ≤ L)
    (hc : ∀ x, x ∈ xs) (hs : xs.Pairwise (fun x y => rank x < rank y))
    (h : Strip P xs) :
    ∃ a b, a ≤ b ∧ b ≤ L ∧ ∀ x, ¬ P x ↔ a < rank x ∧ rank x ≤ b := by
  obtain ⟨l,m,r,rfl,hl,hm,hr'⟩ := h
  have hx := (List.pairwise_append.mp hs).2.2
  rw [← List.append_assoc] at hs
  have hy := (List.pairwise_append.mp hs).2.2
  refine ⟨topRank rank l,topRank rank (l++m),top_le _ (fun x h => rank_le_top _
    (List.mem_append_left _ h)),top_le _ (fun x _ => (hr x).2),?_⟩
  intro x
  rcases List.mem_append.mp (hc x) with h|h
  · simp [hl x h,not_lt.mpr (rank_le_top rank h)]
  have ha : topRank rank l < rank x := by
    have ht : topRank rank l ≤ rank x - 1 := top_le _ fun y hy' =>
      Nat.le_sub_one_of_lt (hx y hy' x h)
    exact lt_of_le_of_lt ht (Nat.sub_lt (hr x).1 (by decide))
  rcases List.mem_append.mp h with h|h
  · exact iff_of_true (hm x h) ⟨ha,rank_le_top _ (List.mem_append_right _ h)⟩
  · have hb : topRank rank (l++m) < rank x := by
      have ht : topRank rank (l++m) ≤ rank x - 1 := top_le _ fun y hy' =>
        Nat.le_sub_one_of_lt (hy y hy' x h)
      exact lt_of_le_of_lt ht (Nat.sub_lt (hr x).1 (by decide))
    simp [hr' x h,not_le.mpr hb]

/-- Weakly timed visits admit two simultaneous rank cuts on the original
lift, allowing the block that wraps across the seam. -/
theorem cyclic_rank_cut {xs ys : List α} {time rank : α → ℕ} {L : ℕ}
    (h : CyclicEndRemoval xs ys) (ht : ys.Pairwise (fun x y => time x ≤ time y))
    (hr : ∀ x, 0 < rank x ∧ rank x ≤ L)
    (hc : ∀ x, x ∈ xs) (hs : xs.Pairwise (fun x y => rank x < rank y)) (n : ℕ) :
    ∃ a b, a ≤ b ∧ b ≤ L ∧
      ((∀ x, time x ≤ n ↔ a < rank x ∧ rank x ≤ b) ∨
       (∀ x, time x ≤ n ↔ ¬ (a < rank x ∧ rank x ≤ b))) := by
  rcases cyclic_time_strip h time n ht with h|h
  · obtain ⟨a,b,hab,hb,he⟩ := rank_strip hr hc hs h
    refine ⟨a,b,hab,hb,.inr fun x => ?_⟩
    rw [← he x,not_not]
  · obtain ⟨a,b,hab,hb,he⟩ := rank_strip hr hc hs h
    refine ⟨a,b,hab,hb,.inl fun x => ?_⟩
    simpa only [not_not] using he x

end Bellman.RightPilot.Arc25
