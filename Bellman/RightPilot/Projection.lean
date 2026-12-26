import Bellman.RightPilot.MovingWeights
import Bellman.RightPilot.Reduction

open Bellman.SO2 Bellman.SO2.S26 Bellman.SO2.S27.EndpointOrder
namespace Bellman.RightPilot

/-- Reconstruct the unvisited subset of the shared alphabet from an endpoint
certificate. Bits outside this alphabet are never used. -/
private def unvisited (m : ℕ) (flip : Bool) : ℕ :=
  (List.finRange 15).foldl (fun acc i =>
    match aeTo25 i with
    | none => acc
    | some q => if m.testBit q.val = flip then acc ||| (1 <<< q.val) else acc) 0

set_option maxHeartbeats 0 in
private theorem endpoint_table :
    ∀ m ∈ (0 :: exactMasks), ∀ f : Bool,
      unvisited m f ∈ (0 :: exactMasks) ∨
      whole11Mask ^^^ unvisited m f ∈ (0 :: exactMasks) := by
  decide +kernel

private theorem fold_eq {α : Type} (xs : List α) (f g : ℕ → α → ℕ)
    (h : ∀ a i, f a i = g a i) (a : ℕ) : xs.foldl f a = xs.foldl g a := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih => simp only [List.foldl_cons, h, ih]

/-- A physical cut cannot split labels at the same vertex. -/
theorem project_cut (xs : List (Fin 15)) (v : Fin 25 → ℕ) (j : ℕ)
    (shared : ∀ i q, aeTo25 i = some q → (i ∈ xs ↔ j < v q))
    (cert : ∃ m, (m ∈ masks 10 ∨ m = 0) ∧ ∃ f : Bool,
      ∀ i ∈ alphabet 10, (m.testBit i.val = true ↔ if f then j < v i else v i ≤ j)) :
    let m := aeTo25Mask (maskOf15 xs)
    m ∈ (0 :: exactMasks) ∨ (whole11Mask ^^^ m) ∈ (0 :: exactMasks) := by
  obtain ⟨m, hm, f, hf⟩ := cert
  have mem : ∀ i : Fin 15, ∀ q : Fin 25, aeTo25 i = some q → q ∈ alphabet 10 := by decide
  have he : aeTo25Mask (maskOf15 xs) = unvisited m f := by
    apply fold_eq
    intro a i
    rw [maskOf15_testBit]
    cases hi : aeTo25 i with
    | none => simp
    | some q =>
      have h := hf q (mem i q hi)
      have heq : (decide (i ∈ xs) = true) ↔ m.testBit q.val = f := by
        rw [decide_eq_true_eq, shared i q hi]
        cases f <;> cases e : m.testBit q.val <;> simp [e] at h ⊢ <;> omega
      simp only [heq]
  dsimp only
  rw [he]
  exact endpoint_table m (List.mem_cons.mpr hm.symm) f

private theorem cut_index {v : Fin 15 → ℕ} {order : List (Fin 15)}
    (ho : CyclicEndRemoval (List.finRange 15) order)
    (ht : order.Pairwise (fun i l => v i ≤ v l)) (j : ℕ) :
    ∃ k ≤ 15, (∀ i, k ≤ order.idxOf i ↔ j < v i) ∧
      ∀ i, i ∈ order.drop k ↔ j < v i := by
  have mem (i : Fin 15) : i ∈ order := ho.perm.mem_iff.mpr (by simp)
  have nd := ho.perm.nodup_iff.mpr (List.nodup_finRange 15)
  have len : order.length = 15 := by simpa using ho.perm.length_eq
  let p (k : ℕ) := k = 15 ∨ ∃ i, order.idxOf i = k ∧ j < v i
  have hex : ∃ k, p k := ⟨15, Or.inl rfl⟩
  classical
  let k := Nat.find hex
  have hidx (i : Fin 15) : k ≤ order.idxOf i ↔ j < v i := by
    constructor
    · intro h
      by_contra! bad
      have hi := List.idxOf_lt_length (mem i)
      have hp : p k := Nat.find_spec hex
      rcases hp with h15 | ⟨l, hl, hv⟩
      · omega
      · have := idxOf_lt_of_mark_time_lt ht (mem i) (mem l) (lt_of_le_of_lt bad hv)
        omega
    · intro h
      exact Nat.find_min' hex (Or.inr ⟨i, rfl, h⟩)
  refine ⟨k, Nat.find_min' hex (Or.inl rfl), hidx, ?_⟩
  intro i
  rw [← hidx]
  constructor
  · intro h
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp h
    simp only [List.getElem_drop]
    rw [List.idxOf_getElem nd]
    omega
  · intro h
    have hi := List.idxOf_lt_length (mem i)
    rw [List.mem_iff_getElem]
    refine ⟨order.idxOf i - k, by simp; omega, ?_⟩
    simp [Nat.add_sub_cancel' h]

/-- Bounds all actual time cuts. At ties the whole block is visited at once. -/
theorem physical_bound_for {z σ M : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℂ} (hn : ‖n‖ = 1) {w : Fin 5 → ℝ} (hw : ValidFor z σ M w)
    {v : Fin 15 → ℕ} {u : Fin 25 → ℕ} {order : List (Fin 15)}
    (ho : CyclicEndRemoval (List.finRange 15) order)
    (ht : order.Pairwise (fun i l => v i ≤ v l))
    (fc : v 14 < v 7) (sf : v 8 ≤ v 14)
    (same : ∀ i q, aeTo25 i = some q → v i = u q) (j : ℕ)
    (cert : ∃ m, (m ∈ masks 10 ∨ m = 0) ∧ ∃ f : Bool,
      ∀ i ∈ alphabet 10, (m.testBit i.val = true ↔ if f then j < u i else u i ≤ j)) :
    ‖∑ i ∈ Finset.univ.filter (fun i => v i ≤ j), aeSource z σ n w i‖ ≤ 1 := by
  obtain ⟨k, hk, hi, hd⟩ := cut_index ho ht j
  have mem (i : Fin 15) : i ∈ order := ho.perm.mem_iff.mpr (by simp)
  have len : order.length = 15 := by simpa using ho.perm.length_eq
  have hf : Finset.univ.filter (fun i => v i ≤ j) =
      Finset.univ.filter (fun i => i ∉ order.drop k) := by
    ext i
    simp only [Finset.mem_filter, hd, not_lt]
  rw [hf]
  by_cases h : k = 0
  · have e : Finset.univ.filter (fun i => i ∉ order.drop k) = ∅ := by
      ext i
      simp [h, mem i]
    rw [e, Finset.sum_empty, norm_zero]
    norm_num
  by_cases h' : k = 15
  · have e : order.drop k = [] := List.drop_eq_nil_of_le (by omega)
    simp [e, ae_force_balance hz σ n w]
  have fs : k ≤ order.idxOf 14 ∨ order.idxOf 8 < k := by
    by_cases h14 : j < v 14
    · exact Or.inl ((hi _).mpr h14)
    · exact Or.inr (lt_of_not_ge fun h8 => h14 (lt_of_lt_of_le ((hi _).mp h8) sf))
  refine cut_bound hz hn w (hw.nonneg 4) hw.second hw.masks ho
    (idxOf_lt_of_mark_time_lt ht (mem _) (mem _) fc) (by omega) (by omega) fs ?_
  exact project_cut _ u j (fun i q hq => by rw [hd, same i q hq]) cert

theorem physical_bound {z σ : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℂ} (hn : ‖n‖ = 1) {w : Fin 5 → ℝ} (hw : ValidWeights z σ w)
    {v : Fin 15 → ℕ} {u : Fin 25 → ℕ} {order : List (Fin 15)}
    (ho : CyclicEndRemoval (List.finRange 15) order)
    (ht : order.Pairwise (fun i l => v i ≤ v l))
    (fc : v 14 < v 7) (sf : v 8 ≤ v 14)
    (same : ∀ i q, aeTo25 i = some q → v i = u q) (j : ℕ)
    (cert : ∃ m, (m ∈ masks 10 ∨ m = 0) ∧ ∃ f : Bool,
      ∀ i ∈ alphabet 10, (m.testBit i.val = true ↔ if f then j < u i else u i ≤ j)) :
    ‖∑ i ∈ Finset.univ.filter (fun i => v i ≤ j), aeSource z σ n w i‖ ≤ 1 :=
  physical_bound_for hz hn (hw.at_mass le_rfl) ho ht fc sf same j cert

end Bellman.RightPilot
