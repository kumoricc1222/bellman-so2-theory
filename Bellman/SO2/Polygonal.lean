import Bellman.SO2.Model

/-!
# An estimate for any finite ordered sequence of points

Attach a balanced list of forces to the points in traversal order. Summation
by parts turns the sum of scalar products into a sum over polygonal edges.
Bounding the prefix forces bounds the total work by a multiple of the length.
-/

namespace Bellman.SO2

noncomputable def chainLength : List ℂ → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: tail => ‖y - x‖ + chainLength (y :: tail)

theorem chainLength_nonneg (xs : List ℂ) : 0 ≤ chainLength xs := by
  induction xs with
  | nil => simp [chainLength]
  | cons x xs ih =>
    cases xs with
    | nil => simp [chainLength]
    | cons y tail => exact add_nonneg (norm_nonneg _) ih

theorem dot_sum_right {ι : Type*} (w : ℂ) (s : Finset ι) (v : ι → ℂ) :
    dot w (∑ i ∈ s, v i) = ∑ i ∈ s, dot w (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [Finset.sum_insert, h, ih]

def totalForce (xs : List (ℂ × ℂ)) : ℂ := (xs.map Prod.snd).sum

noncomputable def totalWork (xs : List (ℂ × ℂ)) : ℝ :=
  (xs.map fun x => dot x.2 x.1).sum

noncomputable def edgeWork (r : ℂ) : List (ℂ × ℂ) → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: tail =>
    dot (r + x.2) (x.1 - y.1) + edgeWork (r + x.2) (y :: tail)

theorem edgeWork_eq (r : ℂ) (xs : List (ℂ × ℂ)) :
    edgeWork r xs = totalWork xs + dot r (xs.headD (0, 0)).1 -
      dot (r + totalForce xs) (xs.getLastD (0, 0)).1 := by
  induction xs generalizing r with
  | nil => simp [edgeWork, totalForce, totalWork]
  | cons x xs ih =>
    cases xs with
    | nil => simp [edgeWork, totalWork, totalForce, add_dot]; ring
    | cons y tail =>
      rw [edgeWork, ih]
      simp only [List.headD_cons, List.getLastD_cons, dot_sub, add_dot]
      have hf : totalForce (x :: y :: tail) = x.2 + totalForce (y :: tail) := rfl
      have hw : totalWork (x :: y :: tail) = dot x.2 x.1 + totalWork (y :: tail) := rfl
      rw [hf, hw]
      simp only [add_dot]
      ring

theorem edgeWork_le (r : ℂ) (xs : List (ℂ × ℂ)) (ρ : ℝ)
    (h : ∀ k, 1 ≤ k → k < xs.length → ‖r + totalForce (xs.take k)‖ ≤ ρ) :
    edgeWork r xs ≤ ρ * chainLength (xs.map Prod.fst) := by
  induction xs generalizing r with
  | nil => simp [edgeWork, chainLength]
  | cons x xs ih =>
    cases xs with
    | nil => simp [edgeWork, chainLength]
    | cons y tail =>
      have hfirst : ‖r + x.2‖ ≤ ρ := by
        simpa [totalForce] using h 1 (by omega) (by simp)
      have hrest : ∀ k, 1 ≤ k → k < (y :: tail).length →
          ‖r + x.2 + totalForce ((y :: tail).take k)‖ ≤ ρ := by
        intro k hk hlt
        have hk' := h (k + 1) (by omega) (by simp_all)
        simpa only [List.take_succ_cons, totalForce, List.map_cons, List.sum_cons,
          add_assoc] using hk'
      have hs := ih (r + x.2) hrest
      have hx : dot (r + x.2) (x.1 - y.1) ≤ ρ * ‖y.1 - x.1‖ := by
        calc
          dot (r + x.2) (x.1 - y.1) ≤ ‖r + x.2‖ * ‖x.1 - y.1‖ := dot_le _ _
          _ ≤ ρ * ‖y.1 - x.1‖ := by
            rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_right hfirst (norm_nonneg _)
      simp only [edgeWork, List.map_cons, chainLength, mul_add]
      exact add_le_add hx hs

theorem balanced_work_le (xs : List (ℂ × ℂ)) {ρ : ℝ}
    (hzero : totalForce xs = 0)
    (h : ∀ k, 1 ≤ k → k < xs.length → ‖totalForce (xs.take k)‖ ≤ ρ) :
    totalWork xs ≤ ρ * chainLength (xs.map Prod.fst) := by
  have he : edgeWork 0 xs = totalWork xs := by
    rw [edgeWork_eq, hzero]
    simp [dot]
  rw [← he]
  exact edgeWork_le 0 xs ρ (by simpa only [zero_add] using h)

end Bellman.SO2
