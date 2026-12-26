import Bellman.SO2.ArcMesh
import Bellman.SO2.FiniteSources

/-! Finite chord meshes with arbitrary chronological visits. -/
open Set Bellman.SO2
namespace Bellman.RightPilot.Arc25
noncomputable section

abbrev MeshSource (a w k : ℕ) := Fin a ⊕ (Fin w × Fin (k+1) × Fin 3)

/-- Each cell carries a balanced triple at its midpoint. -/
def windowLoad {a w : ℕ} (v : Fin a → ℂ) (p q : Fin w → ℝ)
    (D : Fin w → ℝ → Fin 3 → ℂ) (k : ℕ) : MeshSource a w k → ℂ
  | .inl i => v i
  | .inr (s,i,j) => meshWeight (p s) (q s) k • D s (meshMidpoint (p s) (q s) k i.val) j

/-- Prefixes use weak order so all sources at a common visit enter together. -/
def cutPrefix {ι : Type*} [Fintype ι] (v : ι → ℂ) (visit : ι → ℕ) (j : ℕ) : ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i => visit i ≤ j), v i

/-- Sources strictly after the first cut and at or before the second. -/
def betweenCuts {ι : Type*} [Fintype ι] (v : ι → ℂ) (visit : ι → ℕ) (l r : ℕ) : ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i => l < visit i ∧ visit i ≤ r), v i

theorem cutPrefix_sub {ι : Type*} [Fintype ι] (v : ι → ℂ) (visit : ι → ℕ)
    {l r : ℕ} (hlr : l ≤ r) : cutPrefix v visit r - cutPrefix v visit l =
      betweenCuts v visit l r := by
  classical
  simp only [cutPrefix, betweenCuts, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : visit i ≤ l
  · have h' : visit i ≤ r := h.trans hlr
    have hn : ¬ l < visit i := Nat.not_lt.mpr h
    simp [h, h', hn]
  · have h' : l < visit i := Nat.lt_of_not_ge h
    simp [h, h']

/-- A zero cut fixes the origin for bounds on differences of any two cuts. -/
theorem cutPrefix_bound_of_pairs {ι : Type*} [Fintype ι] (v : ι → ℂ) (visit : ι → ℕ)
    (l N : ℕ) (K : ℝ) (hl : cutPrefix v visit l = 0)
    (hp : ∀ r < N, l ≤ r → ‖betweenCuts v visit l r‖ ≤ K)
    (hm : ∀ r < N, r ≤ l → ‖betweenCuts v visit r l‖ ≤ K) :
    ∀ r < N, ‖cutPrefix v visit r‖ ≤ K := by
  intro r hr
  rcases le_total l r with h | h
  · have he := cutPrefix_sub v visit h
    rw [hl, sub_zero] at he
    rw [he]
    exact hp r hr h
  · have he := cutPrefix_sub v visit h
    rw [hl, zero_sub] at he
    have hh := hm r hr h
    rw [← he, norm_neg] at hh
    exact hh

theorem windowLoad_balance {a w : ℕ} (v : Fin a → ℂ) (p q : Fin w → ℝ)
    (D : Fin w → ℝ → Fin 3 → ℂ) (k : ℕ) (hv : ∑ i, v i = 0)
    (hD : ∀ s t, ∑ j, D s t j = 0) : ∑ i, windowLoad v p q D k i = 0 := by
  classical
  rw [Fintype.sum_sum_type]
  change (∑ i, v i) + ∑ i : Fin w × Fin (k+1) × Fin 3,
    meshWeight (p i.1) (q i.1) k • D i.1 (meshMidpoint (p i.1) (q i.1) k i.2.1.val) i.2.2 = 0
  rw [hv, zero_add, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, ← Finset.smul_sum, hD, smul_zero, Finset.sum_const_zero]

/-- Finite lower bound from the true visits and a uniform bound on all cuts.
The local work hypotheses can be supplied by support attainment at each visit. -/
theorem windowLoad_lower {a w : ℕ} (v : Fin a → ℂ) (p q : Fin w → ℝ)
    (D : Fin w → ℝ → Fin 3 → ℂ) (k N : ℕ) (x : ℕ → ℂ)
    (visit : MeshSource a w k → ℕ) (A m ε : ℝ)
    (hv : ∑ i, v i = 0) (hD : ∀ s t, ∑ j, D s t j = 0)
    (hpq : ∀ s, p s ≤ q s) (hw : ∀ s, q s - p s ≤ Real.pi / 2)
    (hvisit : ∀ i, visit i ≤ N)
    (ha : A*m ≤ ∑ i, dot (v i) (x (visit (.inl i))))
    (hs : ∀ s (i : Fin (k+1)), m ≤ ∑ j,
      dot (D s (meshMidpoint (p s) (q s) k i.val) j) (x (visit (.inr (s,i,j)))))
    (hcut : ∀ j < N, ‖cutPrefix (windowLoad v p q D k) visit j‖ ≤ 1+ε) :
    (A + ∑ s, ((k : ℝ)+1)*meshWeight (p s) (q s) k)*m ≤
      (1+ε) * ∑ j ∈ Finset.range N, ‖x (j+1)-x j‖ := by
  classical
  have hh := finite_sources_work_le x visit (windowLoad v p q D k) N (1+ε)
    hvisit (windowLoad_balance v p q D k hv hD) hcut
  rw [Fintype.sum_sum_type] at hh
  change (∑ i, dot (v i) (x (visit (.inl i)))) +
    (∑ i : Fin w × Fin (k+1) × Fin 3,
      dot (meshWeight (p i.1) (q i.1) k • D i.1 (meshMidpoint (p i.1) (q i.1) k i.2.1.val) i.2.2)
        (x (visit (.inr i)))) ≤ _ at hh
  rw [Fintype.sum_prod_type] at hh
  simp_rw [Fintype.sum_prod_type, smul_dot] at hh
  have hsum : (∑ s, ((k : ℝ)+1)*meshWeight (p s) (q s) k)*m ≤
      ∑ s : Fin w, ∑ i : Fin (k+1), ∑ j : Fin 3,
        meshWeight (p s) (q s) k * dot (D s (meshMidpoint (p s) (q s) k i.val) j)
          (x (visit (.inr (s,i,j)))) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro s _
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hs s i) (meshWeight_nonneg (hpq s) (hw s) k))
    simpa only [Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm, mul_comm] using h
  rw [add_mul]
  exact (add_le_add ha hsum).trans hh

end
end Bellman.RightPilot.Arc25
