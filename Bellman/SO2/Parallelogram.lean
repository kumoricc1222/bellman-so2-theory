import Bellman.SO2.CircleMinimum
import Mathlib.Tactic.FinCases

/-! Support of the four vertices of a parallelogram in a rotated forest frame. -/

open Set
open scoped ComplexConjugate

namespace Bellman.SO2

def parallelogramVertices (u v : ℂ) : Set ℂ := {0, u, v, u + v}

theorem parallelogramVertices_compact (u v : ℂ) :
    IsCompact (parallelogramVertices u v) := by
  unfold parallelogramVertices
  exact (isCompact_singleton.insert _ |>.insert _ |>.insert _)

theorem parallelogramVertices_nonempty (u v : ℂ) : (parallelogramVertices u v).Nonempty :=
  ⟨0, mem_insert _ _⟩

theorem support_parallelogramVertices (u v n : ℂ) :
    support (parallelogramVertices u v) n = max 0 (dot n u) + max 0 (dot n v) := by
  let K := parallelogramVertices u v
  have hK := parallelogramVertices_compact u v
  have hu0 : 0 ≤ max 0 (dot n u) := le_max_left _ _
  have hv0 : 0 ≤ max 0 (dot n v) := le_max_left _ _
  apply le_antisymm
  · apply support_le (parallelogramVertices_nonempty _ _)
    intro p hp
    simp only [parallelogramVertices, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact dot_zero n ▸ add_nonneg hu0 hv0
    · exact (le_max_right _ _).trans (le_add_of_nonneg_right hv0)
    · exact (le_max_right _ _).trans (le_add_of_nonneg_left hu0)
    · rw [dot_add]
      exact add_le_add (le_max_right _ _) (le_max_right _ _)
  · rcases le_total 0 (dot n u) with hu | hu <;> rcases le_total 0 (dot n v) with hv | hv
    · rw [max_eq_right hu, max_eq_right hv, ← dot_add]
      exact dot_le_support hK (by simp [parallelogramVertices]) n
    · rw [max_eq_right hu, max_eq_left hv, add_zero]
      exact dot_le_support hK (by simp [parallelogramVertices]) n
    · rw [max_eq_left hu, max_eq_right hv, zero_add]
      exact dot_le_support hK (by simp [parallelogramVertices]) n
    · rw [max_eq_left hu, max_eq_left hv, add_zero, ← dot_zero n]
      exact dot_le_support hK (by simp [parallelogramVertices]) n

noncomputable def frameCost (a b : ℝ) (p : ℂ) : ℝ :=
  (b * |p.re| + a * |p.im| + |dot (normal a b) p|) / 2

private theorem max_zero_eq (x : ℝ) : max 0 x = (x + |x|) / 2 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h, abs_of_nonneg h]; ring
  · rw [max_eq_left h, abs_of_nonpos h]; ring

theorem placementCost_parallelogramVertices (a b : ℝ) (u v r : ℂ) :
    placementCost a b (parallelogramVertices u v) r =
      frameCost a b (r * u) + frameCost a b (r * v) := by
  simp only [placementCost, support_parallelogramVertices, ← dot_mul_right, dot_neg_one,
    dot_neg_I, max_zero_eq, abs_neg, frameCost]
  simp only [dot, normal]
  ring

theorem frameCost_neg (a b : ℝ) (p : ℂ) : frameCost a b (-p) = frameCost a b p := by
  simp [frameCost, Complex.neg_re, Complex.neg_im]

theorem frameCost_smul (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) (p : ℂ) :
    frameCost a b (c • p) = c * frameCost a b p := by
  simp only [frameCost, Complex.smul_re, Complex.smul_im, smul_eq_mul, dot_smul, abs_mul,
    abs_of_nonneg hc]
  ring

theorem frameCost_ge_re {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℂ) :
    |b * p.re| ≤ frameCost a b p := by
  have h := abs_sub_le (b * p.re + a * p.im) 0 (a * p.im)
  rw [add_sub_cancel_right, sub_zero, zero_sub, abs_neg] at h
  unfold frameCost
  rw [← show |b * p.re| = b * |p.re| by rw [abs_mul, abs_of_nonneg hb],
    ← show |a * p.im| = a * |p.im| by rw [abs_mul, abs_of_nonneg ha]]
  change _ ≤ (|b * p.re| + |a * p.im| + |b * p.re + a * p.im|) / 2
  linarith only [h]

theorem frameCost_ge_im {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℂ) :
    |a * p.im| ≤ frameCost a b p := by
  have h := abs_sub_le (b * p.re + a * p.im) 0 (b * p.re)
  rw [add_sub_cancel_left, sub_zero, zero_sub, abs_neg] at h
  unfold frameCost
  rw [← show |b * p.re| = b * |p.re| by rw [abs_mul, abs_of_nonneg hb],
    ← show |a * p.im| = a * |p.im| by rw [abs_mul, abs_of_nonneg ha]]
  change _ ≤ (|b * p.re| + |a * p.im| + |b * p.re + a * p.im|) / 2
  linarith only [h]

theorem frameCost_ge_normal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℂ) :
    |dot (normal a b) p| ≤ frameCost a b p := by
  have h := abs_add_le (b * p.re) (a * p.im)
  unfold frameCost
  rw [← show |b * p.re| = b * |p.re| by rw [abs_mul, abs_of_nonneg hb],
    ← show |a * p.im| = a * |p.im| by rw [abs_mul, abs_of_nonneg ha]]
  change |b * p.re + a * p.im| ≤ (|b * p.re| + |a * p.im| + |b * p.re + a * p.im|) / 2
  linarith only [h]

private noncomputable def parallelogramForms (a b : ℝ) (u v : ℂ) : Fin 6 → ℂ :=
  ![b • (conj u * 1), a • (conj u * Complex.I), conj u * normal a b,
    b • (conj v * 1), a • (conj v * Complex.I), conj v * normal a b]

private theorem dot_one (p : ℂ) : dot 1 p = p.re := by simp [dot]

private theorem dot_I (p : ℂ) : dot Complex.I p = p.im := by simp [dot]

private theorem absLinearSum_parallelogramForms {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u v r : ℂ) :
    absLinearSum (parallelogramForms a b u v) r =
      2 * (frameCost a b (r * u) + frameCost a b (r * v)) := by
  simp only [absLinearSum, parallelogramForms, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, smul_dot, ← dot_mul_right, dot_one, dot_I,
    abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, mul_comm u r, mul_comm v r, frameCost]
  ring

def SideParallel (a b : ℝ) (p : ℂ) : Prop :=
  p.re = 0 ∨ p.im = 0 ∨ dot (normal a b) p = 0

/-- Among the minimizing orientations there is one in which a generator is parallel to a side. -/
theorem frameCost_le_of_sideParallel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℂ)
    {c : ℝ}
    (h : ∀ r : ℂ, ‖r‖ = 1 → SideParallel a b (r * u) ∨ SideParallel a b (r * v) →
      c ≤ frameCost a b (r * u) + frameCost a b (r * v)) :
    ∀ r : ℂ, ‖r‖ = 1 → c ≤ frameCost a b (r * u) + frameCost a b (r * v) := by
  obtain ⟨s, hs, ⟨i, hi⟩, hmin⟩ := exists_min_absLinearSum_at_zero (parallelogramForms a b u v)
  have hpar : SideParallel a b (s * u) ∨ SideParallel a b (s * v) := by
    fin_cases i
    · change dot (b • (conj u * 1)) s = 0 at hi
      refine Or.inl (Or.inl ?_)
      simpa only [smul_dot, ← dot_mul_right, dot_one, mul_comm u s, mul_eq_zero, hb.ne',
        false_or] using hi
    · change dot (a • (conj u * Complex.I)) s = 0 at hi
      refine Or.inl (Or.inr (Or.inl ?_))
      simpa only [smul_dot, ← dot_mul_right, dot_I, mul_comm u s, mul_eq_zero, ha.ne',
        false_or] using hi
    · change dot (conj u * normal a b) s = 0 at hi
      exact Or.inl (Or.inr (Or.inr (by rwa [← dot_mul_right, mul_comm u s] at hi)))
    · change dot (b • (conj v * 1)) s = 0 at hi
      refine Or.inr (Or.inl ?_)
      simpa only [smul_dot, ← dot_mul_right, dot_one, mul_comm v s, mul_eq_zero, hb.ne',
        false_or] using hi
    · change dot (a • (conj v * Complex.I)) s = 0 at hi
      refine Or.inr (Or.inr (Or.inl ?_))
      simpa only [smul_dot, ← dot_mul_right, dot_I, mul_comm v s, mul_eq_zero, ha.ne',
        false_or] using hi
    · change dot (conj v * normal a b) s = 0 at hi
      exact Or.inr (Or.inr (Or.inr (by rwa [← dot_mul_right, mul_comm v s] at hi)))
  intro r hr
  have hle := hmin r hr
  simp only [absLinearSum_parallelogramForms ha.le hb.le] at hle
  have hz := h s hs hpar
  linarith only [hle, hz]

end Bellman.SO2
