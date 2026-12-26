import Bellman.SO2.S29.Force

/-!
# Five exact weight pairs for all orders with F before M before T

The only filtering criterion on the permutation is the order of the three
opposite support contacts. Every accepted weight pair bounds all six cuts.
-/

namespace Bellman.SO2.S29

open Mark

/-- Each pair contains the integer-affine numerators of (6t, 6c) in w = 4z - 1. -/
def anchorWeights : List (Affine × Affine) :=
  [(⟨3, 0⟩, ⟨0, 0⟩), (⟨3, 0⟩, ⟨3, 0⟩), (⟨6, -2⟩, ⟨3, -1⟩),
    (⟨3, 1⟩, ⟨3, -1⟩), (⟨3, 1⟩, ⟨0, 2⟩)]

noncomputable def evalWeights (tc : Affine × Affine) (z : ℝ) : ℝ × ℝ :=
  (tc.1.eval (4 * z - 1) / 6, tc.2.eval (4 * z - 1) / 6)

theorem anchorWeights_bounds {tc : Affine × Affine} (hm : tc ∈ anchorWeights) {z : ℝ}
    (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 1 / 2) :
    let (t, c) := evalWeights tc z
    0 ≤ c ∧ c ≤ t ∧ t ≤ 1 := by
  simp only [anchorWeights, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    dsimp [evalWeights, Affine.eval] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith only [hz0, hz1]

def hasAnchorOrder (order : List Mark) : Bool :=
  decide (order.idxOf F < order.idxOf M ∧ order.idxOf M < order.idxOf T)

def checksFor (tc : Affine × Affine) (order : List Mark) : Bool :=
  decide (prefixForceUsing tc order 7 = (zeroAffine, zeroAffine)) &&
    (List.range 6).all (fun i => prefixCheckUsing tc order (i + 1))

def anchorBlock (x y : Mark) : List (List Mark) :=
  if x = y then []
  else (((cycle.erase x).erase y).permutations'.map (fun tail => x :: y :: tail)).filter hasAnchorOrder

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem anchor_order_count : (cycle.permutations'.filter hasAnchorOrder).length = 840 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem anchorBlock_checks (x y : Mark) :
    (anchorBlock x y).all (fun order => anchorWeights.any (fun tc => checksFor tc order)) = true := by
  cases x <;> cases y <;> decide +kernel

theorem exists_checkingWeights {order : List Mark} (hp : order.Perm cycle)
    (ho : hasAnchorOrder order = true) :
    ∃ tc ∈ anchorWeights, checksFor tc order = true := by
  have hlen : order.length = 7 := hp.length_eq
  obtain _ | ⟨x, _ | ⟨y, tail⟩⟩ := order <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try omega
  have hp₁ := (List.cons_perm_iff_perm_erase.mp hp).2
  have hp₂ := (List.cons_perm_iff_perm_erase.mp hp₁).2
  have hxy : x ≠ y := by
    intro h
    have hn := hp.symm.nodup (by decide : cycle.Nodup)
    exact (List.nodup_cons.mp hn).1 (by simp [h])
  have hm : x :: y :: tail ∈ anchorBlock x y := by
    rw [anchorBlock, if_neg hxy]
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨tail, List.mem_permutations'.mpr hp₂, rfl⟩, ho⟩
  have hc := List.all_eq_true.mp (anchorBlock_checks x y) (x :: y :: tail) hm
  exact List.any_eq_true.mp hc

theorem full_force_of_checks {tc : Affine × Affine} {order : List Mark}
    (h : checksFor tc order = true) :
    prefixForceUsing tc order 7 = (zeroAffine, zeroAffine) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem prefix_sq_of_checks {tc : Affine × Affine} {order : List Mark}
    (h : checksFor tc order = true) {k : ℕ} (hk₀ : 1 ≤ k) (hk₁ : k ≤ 6)
    {z : ℝ} (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 1 / 2) :
    let (x, y) := prefixCoordsUsing tc order k z
    (1 - z) * x ^ 2 + z * y ^ 2 ≤ (1 - z) * (1 + 8 * z) / 9 := by
  have hi : k - 1 ∈ List.range 6 := List.mem_range.mpr (by omega)
  have hc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 (k - 1) hi
  rw [show k - 1 + 1 = k by omega] at hc
  exact prefix_norm_sq_of_check hc hz0 hz1

end Bellman.SO2.S29
