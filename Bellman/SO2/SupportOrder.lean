import Bellman.SO2.Polygonal
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Permutation
import Mathlib.Topology.Connected.Clopen

/-!
# Finite orders and opposite supports

A finite set has a shortest order. For any fixed traversal with positive
width in every direction, some opposite support faces interleave in time.
The support face on one side is visited both before and after a point on
the opposite face.
-/

open Set

namespace Bellman.SO2

theorem exists_shortest_order (xs : List ℂ) :
    ∃ ys : List ℂ, ys.Perm xs ∧ ∀ zs : List ℂ, zs.Perm xs → chainLength ys ≤ chainLength zs := by
  classical
  let S := xs.permutations'.toFinset
  have hin (ys : List ℂ) : ys ∈ S ↔ ys.Perm xs := by simp [S, List.mem_permutations']
  obtain ⟨ys, hy, hm⟩ := S.exists_min_image chainLength ⟨xs, (hin xs).mpr (List.Perm.refl _)⟩
  exact ⟨ys, (hin ys).mp hy, fun zs hz => hm zs ((hin zs).mpr hz)⟩

def MaxAt {m : ℕ} (pts : Fin m → ℂ) (n : ℂ) (i : Fin m) : Prop :=
  ∀ j, dot n (pts j) ≤ dot n (pts i)

theorem exists_maxAt {m : ℕ} [Nonempty (Fin m)] (pts : Fin m → ℂ) (n : ℂ) :
    ∃ i, MaxAt pts n i := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j => dot n (pts j)) Finset.univ_nonempty
  exact ⟨i, fun _ => hi _ (Finset.mem_univ _)⟩

private theorem isClosed_maxAt {m : ℕ} (pts : Fin m → ℂ) (i : Fin m) :
    IsClosed {n | MaxAt pts n i} := by
  have hc (p : ℂ) : Continuous (fun n => dot n p) :=
    (continuous_dot p).congr (fun n => dot_comm p n)
  have he : {n | MaxAt pts n i} = ⋂ j, {n | dot n (pts j) ≤ dot n (pts i)} := by
    ext n
    simp [MaxAt]
  rw [he]
  exact isClosed_iInter fun j => isClosed_le (hc (pts j)) (hc (pts i))

private def separated {m : ℕ} (pts : Fin m → ℂ) : Set ℂ :=
  {n | ∀ i j, MaxAt pts n i → MaxAt pts (-n) j → i < j}

private theorem isOpen_separated {m : ℕ} (pts : Fin m → ℂ) : IsOpen (separated pts) := by
  classical
  let O (i j : Fin m) : Set ℂ := if i < j then univ
    else ({n | MaxAt pts n i} ∩ (fun n : ℂ => -n) ⁻¹' {n | MaxAt pts n j})ᶜ
  have he : separated pts = ⋂ i, ⋂ j, O i j := by
    ext n
    simp only [separated, mem_setOf_eq, mem_iInter]
    constructor
    · intro h i j
      by_cases hh : i < j
      · simp [O, hh]
      · simp only [O, if_neg hh, mem_compl_iff, mem_inter_iff, mem_preimage, mem_setOf_eq]
        rintro ⟨hi, hj⟩
        exact hh (h i j hi hj)
    · intro h i j hi hj
      by_contra hh
      have hn := h i j
      simp only [O, if_neg hh, mem_compl_iff, mem_inter_iff, mem_preimage, mem_setOf_eq] at hn
      exact hn ⟨hi, hj⟩
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases h : i < j
  · simp [O, h]
  · simp only [O, if_neg h]
    exact ((isClosed_maxAt pts i).inter ((isClosed_maxAt pts j).preimage continuous_neg)).isOpen_compl

private theorem exists_unseparated {m : ℕ} [Nonempty (Fin m)] (pts : Fin m → ℂ) :
    ∃ n : ℂ, ‖n‖ = 1 ∧ n ∉ separated pts ∧ -n ∉ separated pts := by
  classical
  let C := Metric.sphere (0 : ℂ) 1
  let A := separated pts
  let B := (fun n : ℂ => -n) ⁻¹' A
  have hC : IsPreconnected C :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _
  have hd : C ∩ (A ∩ B) = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro n hn
    obtain ⟨i, hi⟩ := exists_maxAt pts n
    obtain ⟨j, hj⟩ := exists_maxAt pts (-n)
    have hAB : (∀ i j, MaxAt pts n i → MaxAt pts (-n) j → i < j) ∧
        (∀ i j, MaxAt pts (-n) i → MaxAt pts (-(-n)) j → i < j) := hn.2
    exact (not_lt_of_ge (hAB.1 i j hi hj).le) (hAB.2 j i hj (by simpa using hi))
  apply Classical.byContradiction
  intro h
  have hcover : C ⊆ A ∪ B := by
    intro n hn
    apply Classical.byContradiction
    intro hh
    have hnu : ‖n‖ = 1 := by simpa [C, mem_sphere_iff_norm] using hn
    exact h ⟨n, hnu, fun hA => hh (Or.inl hA), fun hB => hh (Or.inr hB)⟩
  have he := isPreconnected_iff_subset_of_disjoint.mp hC A B (isOpen_separated pts)
    ((isOpen_separated pts).preimage continuous_neg) hcover hd
  have h1 : (1 : ℂ) ∈ C := by simp [C]
  have hn1 : (-1 : ℂ) ∈ C := by simp [C]
  rcases he with hA | hB
  · exact (Set.eq_empty_iff_forall_not_mem.mp hd 1) ⟨h1, hA h1, hA hn1⟩
  · have hb : (-(-1) : ℂ) ∈ A := hB hn1
    rw [neg_neg] at hb
    exact (Set.eq_empty_iff_forall_not_mem.mp hd 1) ⟨h1, hb, hB h1⟩

/-- The positive-width hypothesis makes the two opposite maximizing index sets disjoint. -/
theorem exists_interleaved_supports {m : ℕ} [Nonempty (Fin m)] (pts : Fin m → ℂ)
    (hwidth : ∀ n : ℂ, ‖n‖ = 1 → ∀ i j, MaxAt pts n i → MaxAt pts (-n) j → i ≠ j) :
    ∃ (n : ℂ) (i j k : Fin m), ‖n‖ = 1 ∧ i < j ∧ j < k ∧
      MaxAt pts n i ∧ MaxAt pts (-n) j ∧ MaxAt pts n k := by
  obtain ⟨n, hn, hA, hB⟩ := exists_unseparated pts
  change ¬ ∀ i j, MaxAt pts n i → MaxAt pts (-n) j → i < j at hA
  change ¬ ∀ i j, MaxAt pts (-n) i → MaxAt pts (-(-n)) j → i < j at hB
  rw [neg_neg] at hB
  push_neg at hA hB
  obtain ⟨i, j, hi, hj, hij⟩ := hA
  obtain ⟨k, l, hk, hl, hkl⟩ := hB
  have hji : j < i := lt_of_le_of_ne hij (hwidth n hn i j hi hj).symm
  have hlk : l < k := lt_of_le_of_ne hkl (hwidth n hn l k hl hk)
  rcases lt_or_ge l j with hlj | hlj
  · exact ⟨n, l, j, i, hn, hlj, hji, hl, hj, hi⟩
  · have hjl : j < l := lt_of_le_of_ne hlj (hwidth n hn l j hl hj).symm
    exact ⟨-n, j, l, k, by simpa using hn, hjl, hlk, hj, by simpa using hl, hk⟩

end Bellman.SO2
