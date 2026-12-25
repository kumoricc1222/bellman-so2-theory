import Bellman.Triangle.TraceMask
import Bellman.Calibration.MaskCode

open Bellman.Calibration
noncomputable section
namespace Bellman.General

/-- The two actual cuts in a fixed numbering. W can count arbitrary
nonnegative columns. When the cut wraps, the complementary interval is
taken in that same numbering, without rotating the bit positions. -/
theorem TraceBlock.fixed_weights {boundary p q tail s d : List ℂ}
    (tr : TraceBlock boundary p q tail) (hp : boundary = p ++ s) (hq : boundary = q ++ d)
    (W : List ℂ → ℤ) (plus : ∀ l r, W (l++r) = W l + W r)
    (perm : ∀ l r, l.Perm r → W l = W r) (pos : ∀ l, 0 ≤ W l) :
    (W p ≤ W q ∧ W tail = W q - W p) ∨
    (W q ≤ W p ∧ W tail = W boundary - (W p - W q)) ∨
    (W p = 0 ∧ W q = W boundary ∧ W tail = 0) := by
  obtain ⟨l,r,a,b,c,h,rot,pr,sp,sq⟩ := tr
  have e := perm _ _ pr
  have t := congrArg W h
  have i := congrArg W hp
  have j := congrArg W hq
  have u := congrArg W rot
  simp only [plus] at t i j u
  have w := pos b
  have z := pos c
  have j0 := pos a
  have j1 := pos q
  have y := pos d
  have x := pos p
  rcases sp with h1|h1 <;> rcases sq with h2|h2 <;>
    have e1 := congrArg W h1 <;> have e2 := congrArg W h2 <;>
    simp only [plus] at e1 e2 <;> omega

/-- In the original fixed linear order, the true tail bitset is a gap
mask or its complement. Labels are their zero-based column numbers;
empty lists and a seam with both end copies are permitted. -/
theorem TraceBlock.fixed_mask {boundary p q tail s d : List ℂ}
    (tr : TraceBlock boundary p q tail) (hp : boundary = p ++ s) (hq : boundary = q ++ d)
    (word : ℂ → List ℕ) {k : ℕ} (numbered : boundary.flatMap word = List.range k) :
    let i := (p.flatMap word).length
    let j := (q.flatMap word).length
    let m := ((tail.flatMap word).map fun n => (2:ℤ)^n).sum
    (i ≤ j ∧ m = 2^j - 2^i) ∨ (j ≤ i ∧ m = (2^k-1) - (2^i-2^j)) ∨
    (i = 0 ∧ j = k ∧ m = 0) := by
  let W := fun l : List ℂ => ((l.flatMap word).map fun n => (2:ℤ)^n).sum
  have plus (l r : List ℂ) : W (l++r) = W l + W r := by
    simp [W,List.flatMap_append]
  have perm (l r : List ℂ) (h : l.Perm r) : W l = W r :=
    ((h.flatMap_right word).map _).sum_eq
  have pos (l : List ℂ) : 0 ≤ W l := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    positivity
  have code (n : ℕ) : ((List.range n).map fun j => (2:ℤ)^j).sum = 2^n-1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,pow_succ]; simp; ring
  have codeInit (l r : List ℂ) (h : boundary = l ++ r) : W l = 2^(l.flatMap word).length-1 := by
    have hn := numbered
    rw [h,List.flatMap_append] at hn
    have e := congrArg (List.take (l.flatMap word).length) hn
    have le : (l.flatMap word).length ≤ k := by
      have hh := congrArg List.length hn
      simp only [List.length_append,List.length_range] at hh
      omega
    rw [List.take_left,List.take_range,min_eq_left le] at e
    unfold W
    conv => lhs; rw [e]
    exact code _
  have total : W boundary = 2^k-1 := by unfold W; rw [numbered,code]
  have strict : StrictMono (fun n : ℕ => (2:ℤ)^n) := pow_right_strictMono₀ (by norm_num)
  have h := tr.fixed_weights hp hq W plus perm pos
  rw [codeInit _ _ hp,codeInit _ _ hq,total] at h
  dsimp only
  change ((p.flatMap word).length ≤ (q.flatMap word).length ∧ W tail = _) ∨
    ((q.flatMap word).length ≤ (p.flatMap word).length ∧ W tail = _) ∨
    ((p.flatMap word).length = 0 ∧ (q.flatMap word).length = k ∧ W tail = 0)
  rcases h with ⟨h,e⟩|⟨h,e⟩|⟨h,g,e⟩
  · exact .inl ⟨strict.le_iff_le.mp ((sub_le_sub_iff_right (1:ℤ)).mp h),by linarith⟩
  · exact .inr (.inl ⟨strict.le_iff_le.mp ((sub_le_sub_iff_right (1:ℤ)).mp h),by linarith⟩)
  · refine .inr (.inr ⟨strict.injective ?_,strict.injective ?_,e⟩)
    · simp only [pow_zero]; linarith
    · simpa only [sub_left_inj] using g

end Bellman.General
