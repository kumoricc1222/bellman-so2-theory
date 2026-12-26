import Bellman.RightPilot.Arc25.MeshLower
import Bellman.SO2.FiniteLower

open Set Filter Bellman.SO2
open scoped Topology
namespace Bellman.RightPilot.Arc25

/-- The chord masses converge also for a degenerate window. -/
theorem window_mass_tendsto {p q : ℝ} (hpq : p ≤ q) :
    Tendsto (fun k : ℕ => ((k : ℝ)+1)*meshWeight p q k) atTop (𝓝 (q-p)) := by
  rcases hpq.eq_or_lt with h | h
  · subst q
    simp [meshWeight]
  · exact mesh_mass_tendsto h

/-- Remove the common prefix error and recover the full angular mass. -/
theorem window_mass_lower {w : ℕ} (p q : Fin w → ℝ) (hpq : ∀ s, p s ≤ q s)
    (A m L : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hb : ∀ᶠ k : ℕ in atTop,
      (A + ∑ s, ((k : ℝ)+1)*meshWeight (p s) (q s) k)*m ≤ (1+ε k)*L) :
    (A + ∑ s, (q s-p s))*m ≤ L := by
  have hm := tendsto_finset_sum Finset.univ
    (fun s (_ : s ∈ Finset.univ) => window_mass_tendsto (hpq s))
  have hl : Tendsto (fun k : ℕ =>
      (A + ∑ s, ((k : ℝ)+1)*meshWeight (p s) (q s) k)*m) atTop
      (𝓝 ((A + ∑ s, (q s-p s))*m)) := (tendsto_const_nhds.add hm).mul_const m
  have hr : Tendsto (fun k : ℕ => (1+ε k)*L) atTop (𝓝 L) := by
    simpa only [add_zero, one_mul] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add hε).mul_const L)
  exact le_of_tendsto_of_tendsto hl hr hb

/-- A fixed chain obeying arbitrarily fine weak-cut certificates has the full
support-work lower bound. No strict ordering of visits is required. -/
theorem window_chain_lower {a w : ℕ} (v : Fin a → ℂ) (p q : Fin w → ℝ)
    (D : Fin w → ℝ → Fin 3 → ℂ) (N : ℕ) (x : ℕ → ℂ) (A m : ℝ) (ε : ℕ → ℝ)
    (visit : ∀ k, MeshSource a w k → ℕ)
    (hv : ∑ i, v i = 0) (hD : ∀ s t, ∑ j, D s t j = 0)
    (hpq : ∀ s, p s ≤ q s) (hw : ∀ s, q s-p s ≤ Real.pi/2)
    (hvisit : ∀ k i, visit k i ≤ N)
    (ha : ∀ k, A*m ≤ ∑ i, dot (v i) (x (visit k (.inl i))))
    (hs : ∀ k s (i : Fin (k+1)), m ≤ ∑ j,
      dot (D s (meshMidpoint (p s) (q s) k i.val) j) (x (visit k (.inr (s,i,j)))))
    (hcut : ∀ k, ∀ j < N, ‖cutPrefix (windowLoad v p q D k) (visit k) j‖ ≤ 1+ε k)
    (hε : Tendsto ε atTop (𝓝 0)) :
    (A + ∑ s, (q s-p s))*m ≤ ∑ j ∈ Finset.range N, ‖x (j+1)-x j‖ := by
  apply window_mass_lower p q hpq A m _ ε hε
  exact Filter.Eventually.of_forall fun k =>
    windowLoad_lower v p q D k N x (visit k) A m (ε k) hv hD hpq hw
      (hvisit k) (ha k) (hs k) (hcut k)

end Bellman.RightPilot.Arc25
