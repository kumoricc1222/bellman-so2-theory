import Bellman.Calibration.Cuts
import Bellman.Calibration.Angles

open Set
noncomputable section
namespace Bellman.Calibration

/-- The ordered marks between cuts i and j. Cut i lies after i marks. -/
def gapSlice {α : Type*} (xs : List α) (i j : ℕ) : List α :=
  (xs.take j).drop i

def cutRank {α : Type*} (keep : α → Bool) (xs : List α) (i : ℕ) : ℕ :=
  ((xs.take i).filter keep).length

theorem gapSlice_split {α : Type*} (xs : List α) {i j : ℕ} (h : i ≤ j) :
    xs.take i ++ gapSlice xs i j = xs.take j := by
  have ht : (xs.take j).take i = xs.take i := by
    rw [List.take_take, min_eq_left h]
  simpa only [gapSlice, ht] using List.take_append_drop i (xs.take j)

theorem take_filter_rank {α : Type*} (keep : α → Bool) (xs : List α) (i : ℕ) :
    (xs.filter keep).take (cutRank keep xs i) = (xs.take i).filter keep := by
  have he : xs.filter keep = (xs.take i).filter keep ++ (xs.drop i).filter keep := by
    rw [← List.filter_append, List.take_append_drop]
  rw [he]
  simp [cutRank]

/-- Deleting labels maps each original cut to the number of retained labels
before it. The interval between the new cuts is the filtered interval. -/
theorem filter_gapSlice {α : Type*} (keep : α → Bool) (xs : List α)
    {i j : ℕ} (h : i ≤ j) :
    gapSlice (xs.filter keep) (cutRank keep xs i) (cutRank keep xs j) =
      (gapSlice xs i j).filter keep := by
  unfold gapSlice
  rw [take_filter_rank]
  have he := congrArg (List.filter keep) (gapSlice_split xs h)
  simp only [List.filter_append] at he
  rw [← he]
  simp [cutRank, gapSlice]

theorem cutRank_eq_of_empty_gap {α : Type*} (keep : α → Bool) (xs : List α)
    {i j : ℕ} (h : i ≤ j) (empty : (gapSlice xs i j).filter keep = []) :
    cutRank keep xs i = cutRank keep xs j := by
  have he := congrArg (List.filter keep) (gapSlice_split xs h)
  rw [List.filter_append,empty,List.append_nil] at he
  exact congrArg List.length he

theorem merged_gap {α : Type*} (keep : α → Bool) (xs : List α)
    {i j : ℕ} (h : i ≤ j) :
    (xs.filter keep).take (cutRank keep xs j) =
      (xs.filter keep).take (cutRank keep xs i) ++ (gapSlice xs i j).filter keep := by
  rw [take_filter_rank, take_filter_rank, ← List.filter_append, gapSlice_split xs h]

/-- Deleted zero marks do not change the accumulated force at any cut. -/
theorem cut_force_filter {α V : Type*} [AddCommMonoid V] (keep : α → Bool)
    (f : α → V) (xs : List α) (i : ℕ)
    (zero : ∀ x ∈ xs, keep x = false → f x = 0) :
    (((xs.filter keep).take (cutRank keep xs i)).map f).sum =
      ((xs.take i).map f).sum := by
  have aux (ys : List α) (h : ys.Sublist xs) :
      ((ys.filter keep).map f).sum = (ys.map f).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have hy : y ∈ xs := h.subset (by simp)
      have hys : ys.Sublist xs := (List.sublist_cons_self y ys).trans h
      cases hk : keep y with
      | false => simp [hk, zero y hy hk, ih hys]
      | true => simp [hk, ih hys]
  rw [take_filter_rank]
  exact aux _ (List.take_sublist _ _)

theorem gap_force {α V : Type*} [AddCommGroup V] (f : α → V) (xs : List α)
    {i j : ℕ} (h : i ≤ j) :
    ((gapSlice xs i j).map f).sum = ((xs.take j).map f).sum - ((xs.take i).map f).sum := by
  have he := congrArg (fun ys : List α => (ys.map f).sum) (gapSlice_split xs h)
  simp only [List.map_append, List.sum_append] at he
  exact eq_sub_of_add_eq' he

/-- For the standard ordered labels the actual slice is the integer interval. -/
theorem gapSlice_range {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    gapSlice (List.range k) i j = List.range' i (j-i) := by
  have he : List.range i ++ List.range' i (j-i) = List.range j := by
    simpa only [← List.range_eq_range', zero_add, one_mul, Nat.add_sub_of_le hij] using
      (List.range'_append (s := 0) (m := i) (n := j-i) (step := 1))
  unfold gapSlice
  rw [List.take_range, min_eq_left hjk, ← he]
  simp

theorem gapSlice_range_finset {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (gapSlice (List.range k) i j).toFinset = Finset.Ico i j := by
  rw [gapSlice_range hij hjk]
  ext n
  simp only [List.mem_toFinset, List.mem_range', Finset.mem_Ico]
  constructor
  · rintro ⟨r,hr,he⟩
    omega
  · rintro ⟨hl,hr⟩
    exact ⟨n-i,by omega,by omega⟩

theorem gap_mask {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (∑ n ∈ (gapSlice (List.range k) i j).toFinset, (2:ℤ)^n) = 2^j - 2^i := by
  rw [gapSlice_range_finset hij hjk, binary_gap_mask hij]

theorem gap_force_complement {α V : Type*} [Fintype α] [DecidableEq α] [AddCommGroup V]
    (f : α → V) (bal : ∑ x, f x = 0) (D : Finset α) :
    (∑ x ∈ Finset.univ \ D, f x) = -(∑ x ∈ D, f x) :=
  sum_complement_eq_neg f bal D

/-- The complementary ordered pieces consist of the prefix before the first
cut and the suffix after the second cut. -/
theorem gap_complement_force {α V : Type*} [AddCommGroup V]
    (f : α → V) (xs : List α) {i j : ℕ} (h : i ≤ j)
    (bal : (xs.map f).sum = 0) :
    (((xs.take i ++ xs.drop j).map f).sum) = -((gapSlice xs i j).map f).sum := by
  have he : (xs.take i ++ gapSlice xs i j) ++ xs.drop j = xs := by
    rw [gapSlice_split xs h, List.take_append_drop]
  have he' := congrArg (fun ys : List α => (ys.map f).sum) he
  simp only [List.map_append, List.sum_append] at he' ⊢
  rw [bal] at he'
  exact eq_neg_of_add_eq_zero_left (by
    calc
      _ = ((xs.take i).map f).sum + ((gapSlice xs i j).map f).sum +
          ((xs.drop j).map f).sum := by abel
      _ = 0 := he')

/-- The complement mask uses exactly the labels outside the actual slice. -/
theorem gap_mask_complement {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (∑ n ∈ Finset.range k \ (gapSlice (List.range k) i j).toFinset, (2:ℤ)^n) =
      (2^k-1) - (2^j-2^i) := by
  rw [gapSlice_range_finset hij hjk]
  have hs : Finset.Ico i j ⊆ Finset.range k := by
    intro n hn
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hn).2.trans_le hjk)
  have he := Finset.sum_sdiff hs (f := fun n => (2:ℤ)^n)
  rw [binary_prefix_sum, binary_gap_mask hij] at he
  exact eq_sub_of_add_eq he

/-- After deletion of zero-force marks, every pair of original cuts has the
same force difference at its two ranked cuts, including coincident ranks. -/
theorem gap_force_filter {α V : Type*} [AddCommGroup V] (keep : α → Bool)
    (f : α → V) (xs : List α) {i j : ℕ} (h : i ≤ j)
    (zero : ∀ x ∈ xs, keep x = false → f x = 0) :
    ((gapSlice (xs.filter keep) (cutRank keep xs i) (cutRank keep xs j)).map f).sum =
      ((gapSlice xs i j).map f).sum := by
  rw [filter_gapSlice keep xs h]
  have aux (ys : List α) (hy : ys.Sublist xs) :
      ((ys.filter keep).map f).sum = (ys.map f).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have hys := (List.sublist_cons_self y ys).trans hy
      cases hk : keep y with
      | false => simp [hk, zero y (hy.subset (by simp)) hk, ih hys]
      | true => simp [hk, ih hys]
  apply aux
  exact (List.drop_sublist _ _).trans (List.take_sublist _ _)

/-- True cuts between whole blocks select precisely the intervening blocks.
No cut is made inside a repeated-vertex block. -/
theorem block_gapSlice {α β : Type*} (block : α → List β) (a b c : List α) :
    gapSlice ((a ++ b ++ c).flatMap block) (a.flatMap block).length
      ((a.flatMap block).length + (b.flatMap block).length) = b.flatMap block := by
  rw [List.flatMap_append, List.flatMap_append]
  generalize a.flatMap block = x
  generalize b.flatMap block = y
  generalize c.flatMap block = z
  unfold gapSlice
  rw [← List.length_append, List.take_left]
  simp
/-- Filtering marks after taking a whole-block cut preserves the selected
whole-block interval, even when some or all blocks become empty. -/
theorem filtered_block_gapSlice {α β : Type*} (block : α → List β)
    (keep : β → Bool) (a b c : List α) :
    let xs := (a ++ b ++ c).flatMap block
    gapSlice (xs.filter keep) (cutRank keep xs (a.flatMap block).length)
      (cutRank keep xs ((a.flatMap block).length + (b.flatMap block).length)) =
        (b.flatMap block).filter keep := by
  dsimp only
  rw [filter_gapSlice keep _ (Nat.le_add_right _ _), block_gapSlice]

end Bellman.Calibration







