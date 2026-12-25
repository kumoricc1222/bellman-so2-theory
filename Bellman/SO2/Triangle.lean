import Bellman.SO2.Model
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases

/-! The strict inequalities of the model are exactly the topological interior
of the convex hull of the three normalized vertices. -/

open Set

namespace Bellman.SO2

def closedHalfPlane (n : ℂ) (c : ℝ) : Set ℂ := {p | dot n p ≤ c}

theorem interior_halfPlane {n : ℂ} (hn : n ≠ 0) (c : ℝ) :
    interior (closedHalfPlane n c) = {p | dot n p < c} := by
  classical
  apply Subset.antisymm
  · intro p hp
    change dot n p < c
    by_contra! h
    obtain ⟨ε, he, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    have hnorm : 0 < ‖n‖ := norm_pos_iff.mpr hn
    let d := ε / (2 * ‖n‖)
    have hd : 0 < d := div_pos he (by positivity)
    have hdist : dist (p + d • n) p < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
      have hcalc : d * ‖n‖ = ε / 2 := by
        dsimp [d]
        field_simp [hnorm.ne']
        ring
      rw [hcalc]
      linarith only [he]
    have hc' : p + d • n ∈ closedHalfPlane n c := interior_subset (hball hdist)
    change dot n (p + d • n) ≤ c at hc'
    rw [dot_add, dot_smul, dot_self] at hc'
    have hpos : 0 < d * ‖n‖ ^ 2 := by positivity
    linarith only [hc', h, hpos]
  · exact interior_maximal (fun p hp => le_of_lt (show dot n p < c from hp))
      (isOpen_lt (continuous_dot n) continuous_const)

def closedTriangle (a b : ℝ) : Set ℂ :=
  (closedHalfPlane (-1) 0 ∩ closedHalfPlane (-Complex.I) 0) ∩
    closedHalfPlane (normal a b) (a * b)

theorem mem_closedTriangle {a b : ℝ} {p : ℂ} :
    p ∈ closedTriangle a b ↔ 0 ≤ p.re ∧ 0 ≤ p.im ∧ dot (normal a b) p ≤ a * b := by
  simp only [closedTriangle, mem_inter_iff, closedHalfPlane, mem_setOf_eq, dot_neg_one,
    dot_neg_I, neg_nonpos]
  tauto

theorem triangleInterior_eq_interior {a b : ℝ} (hb : 0 < b) :
    triangleInterior a b = interior (closedTriangle a b) := by
  have hn : normal a b ≠ 0 := fun h => hb.ne' (congrArg Complex.re h)
  rw [closedTriangle, interior_inter, interior_inter, interior_halfPlane (by norm_num : (-1 : ℂ) ≠ 0),
    interior_halfPlane (neg_ne_zero.mpr Complex.I_ne_zero), interior_halfPlane hn]
  ext p
  simp only [triangleInterior, mem_setOf_eq, mem_inter_iff, dot_neg_one, dot_neg_I, neg_neg_iff_pos]
  tauto

def triangleVertices (a b : ℝ) : Set ℂ := {0, ⟨a, 0⟩, ⟨0, b⟩}

theorem closedTriangle_eq_convexHull {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    closedTriangle a b = convexHull ℝ (triangleVertices a b) := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨hr, hi, hdot⟩ := mem_closedTriangle.mp hp
    have hdot' : b * p.re + a * p.im ≤ a * b := hdot
    let x := p.re / a
    let y := p.im / b
    have hx : 0 ≤ x := div_nonneg hr ha.le
    have hy : 0 ≤ y := div_nonneg hi hb.le
    have hxy : x + y ≤ 1 := by
      have he : x + y = (b * p.re + a * p.im) / (a * b) := by
        dsimp [x, y]
        field_simp [ha.ne', hb.ne']
        ring
      rw [he]
      exact (div_le_iff₀ (mul_pos ha hb)).mpr (by simpa only [one_mul] using hdot')
    let w : Fin 3 → ℝ := ![1 - x - y, x, y]
    let v : Fin 3 → ℂ := ![0, ⟨a, 0⟩, ⟨0, b⟩]
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _
      fin_cases i
      · change 0 ≤ 1 - x - y
        linarith only [hxy]
      · exact hx
      · exact hy
    have hsum : ∑ i, w i = 1 := by
      simp only [w, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ]
      ring
    have hmem (i : Fin 3) : v i ∈ triangleVertices a b := by
      fin_cases i
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_insert _ _)
      · exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))
    have hp' := (convex_convexHull ℝ (triangleVertices a b)).sum_mem hw hsum
      (fun i _ => subset_convexHull ℝ (triangleVertices a b) (hmem i))
    have he : (∑ i, w i • v i) = p := by
      simp only [w, v, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, smul_zero, zero_add, add_zero]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, mul_zero, add_zero, x]
        exact div_mul_cancel₀ _ ha.ne'
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, mul_zero, zero_add, y]
        exact div_mul_cancel₀ _ hb.ne'
    rwa [he] at hp'
  · apply convexHull_min
    · intro p hp
      simp only [triangleVertices, mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;>
        simp only [mem_closedTriangle, Complex.zero_re, Complex.zero_im, dot_zero, dot, normal,
          mul_zero, zero_mul, add_zero, zero_add, mul_comm b a, le_refl, true_and, and_true] <;>
        positivity
    · intro p hp q hq u v hu hv huv
      obtain ⟨hpr, hpi, hpd⟩ := mem_closedTriangle.mp hp
      obtain ⟨hqr, hqi, hqd⟩ := mem_closedTriangle.mp hq
      apply mem_closedTriangle.mpr
      refine ⟨?_, ?_, ?_⟩
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
        positivity
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
        positivity
      · rw [dot_add, dot_smul, dot_smul]
        calc
          _ ≤ u * (a * b) + v * (a * b) :=
            add_le_add (mul_le_mul_of_nonneg_left hpd hu) (mul_le_mul_of_nonneg_left hqd hv)
          _ = _ := by rw [← add_mul, huv, one_mul]

theorem triangleInterior_eq_convexHull_interior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    triangleInterior a b = interior (convexHull ℝ (triangleVertices a b)) := by
  rw [triangleInterior_eq_interior hb, closedTriangle_eq_convexHull ha hb]

theorem closedHalfPlane_convex (n : ℂ) (c : ℝ) : Convex ℝ (closedHalfPlane n c) := by
  intro p hp q hq u v hu hv huv
  change dot n p ≤ c at hp
  change dot n q ≤ c at hq
  change dot n (u • p + v • q) ≤ c
  rw [dot_add, dot_smul, dot_smul]
  calc
    _ ≤ u * c + v * c := add_le_add (mul_le_mul_of_nonneg_left hp hu)
      (mul_le_mul_of_nonneg_left hq hv)
    _ = c := by rw [← add_mul, huv, one_mul]

theorem support_convexHull_eq {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℂ) :
    support (convexHull ℝ K) n = support K n := by
  have hc : convexHull ℝ K ⊆ closedHalfPlane n (support K n) :=
    convexHull_min (fun _ hp => dot_le_support hK hp n) (closedHalfPlane_convex n _)
  apply le_antisymm
  · exact support_le (hne.mono (subset_convexHull ℝ K)) hc
  · obtain ⟨p, hp, he⟩ := support_attained hK hne n
    have hupper : BddAbove (dot n '' convexHull ℝ K) :=
      ⟨support K n, fun _ ⟨q, hq, h⟩ => h ▸ hc hq⟩
    rw [← he]
    exact le_csSup hupper (mem_image_of_mem _ (subset_convexHull ℝ K hp))

end Bellman.SO2
