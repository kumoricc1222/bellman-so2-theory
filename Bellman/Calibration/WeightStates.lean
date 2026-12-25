import Bellman.Calibration.Cuts
import Mathlib.Data.Finset.Interval

open scoped BigOperators
namespace Bellman.Calibration

/-- Constraints on one fixed weight vector, propagated through a word of steps.
The initial constraint is included even for the empty word. -/
def feasibleFrom {S A W : Type*} (step : S → A → S) (test : S → Set W) :
    S → List A → Set W
  | s, [] => test s
  | s, a :: as => test s ∩ feasibleFrom step test (step s a) as

theorem feasibleFrom_append {S A W : Type*} (step : S → A → S)
    (test : S → Set W) (s : S) (u v : List A) :
    feasibleFrom step test s (u ++ v) =
      feasibleFrom step test s u ∩ feasibleFrom step test (u.foldl step s) v := by
  induction u generalizing s with
  | nil =>
    cases v with
    | nil => simp [feasibleFrom]
    | cons a v => simp [feasibleFrom, ← Set.inter_assoc]
  | cons a u ih =>
    simp only [List.cons_append, feasibleFrom, List.foldl_cons, ih, Set.inter_assoc]

/-- A relation preserving tests and transitions allows replacement of either
state for every possible continuation, with the same individual weight. -/
theorem feasibleFrom_equiv {S A W : Type*} (step : S → A → S)
    (test : S → Set W) (rel : S → S → Prop)
    (ht : ∀ s t, rel s t → test s = test t)
    (hs : ∀ s t, rel s t → ∀ a, rel (step s a) (step t a))
    {s t : S} (h : rel s t) (word : List A) :
    feasibleFrom step test s word = feasibleFrom step test t word := by
  induction word generalizing s t with
  | nil => exact ht _ _ h
  | cons a w ih =>
    simp only [feasibleFrom, ht _ _ h, ih (hs _ _ h a)]

/-- Prefix constraints may differ before a merge. Retain their intersection
with the common future, so that no change of weights is permitted. -/
theorem feasible_merge {S A W : Type*} (step : S → A → S)
    (test : S → Set W) (rel : S → S → Prop)
    (ht : ∀ s t, rel s t → test s = test t)
    (hs : ∀ s t, rel s t → ∀ a, rel (step s a) (step t a))
    (s t : S) (u v w : List A) (h : rel (u.foldl step s) (v.foldl step t)) :
    feasibleFrom step test s (u ++ w) ∩ feasibleFrom step test t (v ++ w) =
      (feasibleFrom step test s u ∩ feasibleFrom step test t v) ∩
        feasibleFrom step test (u.foldl step s) w := by
  rw [feasibleFrom_append, feasibleFrom_append,
    ← feasibleFrom_equiv step test rel ht hs h w]
  ext x
  simp only [Set.mem_inter_iff]
  tauto

/-- A zero step with unchanged state imposes the same test twice. -/
theorem feasible_zero_step {S A W : Type*} (step : S → A → S)
    (test : S → Set W) (s : S) (a : A) (h : step s a = s) (w : List A) :
    feasibleFrom step test s (a :: w) = feasibleFrom step test s w := by
  rw [feasibleFrom, h]
  cases w <;> simp [feasibleFrom]

/-- Empty blocks carry no additional constraints. -/
theorem feasible_empty_block {S A W : Type*} (step : S → A → S)
    (test : S → Set W) (s : S) (w : List A) :
    feasibleFrom step test s ([] ++ w) = feasibleFrom step test s w := rfl

/-- Binary masks for a half-open gap. -/
def gapMask (i j : ℕ) : ℕ := ∑ k ∈ Finset.Ico i j, 2^k

theorem gapMask_eq {i j : ℕ} (h : i ≤ j) : gapMask i j = 2^j - 2^i := by
  induction j, h using Nat.le_induction with
  | base => simp [gapMask]
  | succ j hij ih =>
    rw [gapMask, Finset.sum_Ico_succ_top hij, ← gapMask, ih, pow_succ]
    have hp : 2^i ≤ 2^j := Nat.pow_le_pow_right (by decide) hij
    omega

@[simp] theorem gapMask_empty (i : ℕ) : gapMask i i = 0 := by
  simp [gapMask]

/-- Removing zero-force labels leaves every subset sum unchanged. -/
theorem sum_filter_nonzero {ι V : Type*} [DecidableEq ι]
    [AddCommMonoid V] [DecidableEq V] (v : ι → V) (s : Finset ι) :
    ∑ i ∈ s.filter (fun i => v i ≠ 0), v i = ∑ i ∈ s, v i := by
  classical
  exact Finset.sum_filter_of_ne (fun i hi hn => hn)

/-- A mask tests the norm of the force sum for each common weight. -/
def maskTest {ι W : Type*} (f : W → ι → ℂ) (R : ℝ)
    (s : Finset ι) : Set W := {w | ‖∑ i ∈ s, f w i‖ ≤ R}

theorem maskTest_complement {ι W : Type*} [Fintype ι] [DecidableEq ι]
    (f : W → ι → ℂ) (hb : ∀ w, ∑ i, f w i = 0) (R : ℝ) (s : Finset ι) :
    maskTest f R (Finset.univ \ s) = maskTest f R s := by
  ext w
  simp only [maskTest, Set.mem_setOf_eq, sum_complement_eq_neg _ (hb w), norm_neg]

/-- Deleting labels that carry zero for every weight preserves the feasible
set, including when the remaining mask is empty. -/
theorem maskTest_delete_zero {ι W : Type*} [DecidableEq ι]
    (f : W → ι → ℂ) (R : ℝ) (s : Finset ι) (z : ι → Prop)
    [DecidablePred z] (hz : ∀ w i, z i → f w i = 0) :
    maskTest f R (s.filter (fun i => ¬ z i)) = maskTest f R s := by
  ext w
  have he : (∑ i ∈ s.filter (fun i => ¬ z i), f w i) = ∑ i ∈ s, f w i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    have : z i := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hi, h⟩)
    exact hz w i this
  simp only [maskTest, Set.mem_setOf_eq, he]

/-- The empty mask always passes for a nonnegative bound. -/
theorem maskTest_empty {ι W : Type*} (f : W → ι → ℂ) {R : ℝ}
    (h : 0 ≤ R) : maskTest f R ∅ = Set.univ := by
  ext w
  simp [maskTest, h]

/-- A path of masks uses a single weight throughout. -/
theorem mem_feasibleFrom_iff {S A W : Type*} (step : S → A → S)
    (test : S → Set W) (s : S) (word : List A) (w : W) :
    w ∈ feasibleFrom step test s word ↔
      w ∈ test s ∧ ∀ k : ℕ, k < word.length →
        w ∈ test ((word.take (k+1)).foldl step s) := by
  induction word generalizing s with
  | nil => simp [feasibleFrom]
  | cons a word ih =>
    simp only [feasibleFrom, Set.mem_inter_iff, ih]
    constructor
    · rintro ⟨hs, ht, hw⟩
      refine ⟨hs, ?_⟩
      intro k hk
      cases k with
      | zero => simpa using ht
      | succ k =>
        simpa [List.take_succ_cons] using hw k (by simpa using hk)
    · rintro ⟨hs, hw⟩
      refine ⟨hs, ?_, ?_⟩
      · simpa using hw 0 (by simp)
      · intro k hk
        simpa [List.take_succ_cons] using hw (k+1) (by simpa using hk)

end Bellman.Calibration

