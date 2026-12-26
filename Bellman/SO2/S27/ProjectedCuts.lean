import Bellman.SO2.S27.FiniteGate

/-! A cut stored on a projected order can omit zero-weight sources. Either
side of a cut has the same force norm because the complete load balances. -/
namespace Bellman.SO2.S27

open Set

private theorem prefixForce_zero (z l q : ℝ) (n : ℂ) (w : Fin 10 → ℝ) (split : ℝ) :
    prefixForce z l q n w split 0 = 0 := by
  simp [prefixForce,Nat.zero_testBit]

theorem prefixForce_agrees {z l q : ℝ} (n : ℂ) (w : Fin 10 → ℝ) (split : ℝ)
    (visit : Fin 25 → ℕ) (j mask : ℕ) (flip : Bool)
    (h : ∀ i : AtomicSource, sourceForce z l q n w split i ≠ 0 →
      (mask.testBit (sourceLabel i).val = true ↔
        if flip then j < visit (sourceLabel i) else visit (sourceLabel i) ≤ j)) :
    prefixForce z l q n w split mask =
      ∑ i ∈ Finset.univ.filter (fun i : AtomicSource =>
        if flip then j < visit (sourceLabel i) else visit (sourceLabel i) ≤ j),
        sourceForce z l q n w split i := by
  classical
  unfold prefixForce
  rw [forceAtLabel_cut]
  simp only [Finset.sum_filter,Finset.mem_filter,Finset.mem_univ,true_and]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : sourceForce z l q n w split i = 0
  · simp [hi]
  · simp only [h i hi]

theorem GateRow.mass_le_chain_of_projected_cuts (z : Icc (1/4 : ℝ) S28.e27)
    {r : GateRow} {gates : List Gate}
    (hz : r.Z.Contains (z:ℝ)) (hc : r.check gates = true) {g : Gate} (hg : g ∈ gates)
    {n : ℂ} (hn : ‖n‖ = 1) {K : Set ℂ} (x : ℕ → ℂ) (visit : Fin 25 → ℕ) (k : ℕ) {m : ℝ}
    (hm : 0 ≤ m) (hv : ∀ i, visit i ≤ k)
    (hs : AtomicContacts z (branchAngles z).1 (branchAngles z).2 n K (fun i => x (visit i)))
    (hforest : ∀ f, m ≤ supportCost (legA z) (legB z) K
      (forestNormal z (branchAngles z).1 (branchAngles z).2 n f))
    (hcuts : ∀ j < k, ∃ mask, (mask ∈ g.masks ∨ mask = 0) ∧ ∃ flip : Bool,
      ∀ i : AtomicSource,
        sourceForce z (branchAngles z).1 (branchAngles z).2 n (fun f => g.weight f) g.split i ≠ 0 →
      (mask.testBit (sourceLabel i).val = true ↔
        if flip then j < visit (sourceLabel i) else visit (sourceLabel i) ≤ j)) :
    candidateMass z*m ≤ ∑ j ∈ Finset.range k, ‖x (j+1)-x j‖ := by
  obtain ⟨hw,hM,hcut⟩ := r.check_sound z hz hc hg
  have hparam : (z:ℝ) ∈ Icc 0 1 :=
    ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  apply (mul_le_mul_of_nonneg_right hM.le hm).trans
  refine finite_mass_le_traversal hparam x visit k m hs (fun f => g.weight f) hw g.split hv hforest ?_
  intro j hj
  obtain ⟨mask,hmask,flip,he⟩ := hcuts j hj
  let l := (branchAngles z).1
  let q := (branchAngles z).2
  let w (f : Fin 10) : ℝ := g.weight f
  let c := sourceForce z l q n w g.split
  have hN : ‖prefixForce z l q n w g.split mask‖ ≤ 1 := by
    rcases hmask with hm | rfl
    · exact hcut mask hm n hn
    · rw [prefixForce_zero,norm_zero]
      exact zero_le_one
  rw [prefixForce_agrees n w g.split visit j mask flip he] at hN
  cases flip
  · exact hN
  · change ‖∑ i ∈ Finset.univ.filter (fun i => j < visit (sourceLabel i)), c i‖ ≤ 1 at hN
    have hbal : ∑ i, c i = 0 := finite_force_balance hparam l q n w g.split
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i => visit (sourceLabel i) ≤ j)] at hbal
    simp only [not_le] at hbal
    change ‖∑ i ∈ Finset.univ.filter (fun i => visit (sourceLabel i) ≤ j), c i‖ ≤ 1
    rw [eq_neg_of_add_eq_zero_left hbal,norm_neg]
    exact hN

end Bellman.SO2.S27
