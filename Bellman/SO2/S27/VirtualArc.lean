import Bellman.SO2.S27.Candidate
import Bellman.SO2.ArcForce

namespace Bellman.SO2.S27
open Set

/-- The extra hypotenuse load at the corner is exactly the chord of the
unit tangent curve between the old and new arc starts. -/
theorem corner_force_eq_chord (z l : ℝ) :
    tangent l - tangent (entryAngle z l) =
      (2 * Real.sin (delta z l)) • cis (-Real.arcsin (legB z)) := by
  have h := tangent_chord l (entryAngle z l)
  have hhalf : (entryAngle z l-l)/2 = delta z l := by unfold entryAngle delta; ring
  have hmid : (l+entryAngle z l)/2 = -Real.arcsin (legB z) := by unfold entryAngle; ring
  rw [hhalf,hmid] at h
  rw [← neg_sub, h, neg_smul, neg_neg]

private theorem extend_window {t : ℕ → ℝ} {c : ℕ → ℝ} {n : ℕ} {l s : ℝ}
    (ht : MonotoneOn t (Iic n)) (hl : l ≤ t 0)
    (hc : ∀ i < n, c i ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    let T : ℕ → ℝ := fun i => match i with | 0 => l | j+1 => t j
    let C : ℕ → ℝ := fun i => match i with | 0 => s | j+1 => c j
    MonotoneOn T (Iic (n+1)) ∧ (∀ i < n+1, C i ∈ Icc 0 1) ∧
      (∑ i ∈ Finset.range (n+1), C i • (tangent (T (i+1))-tangent (T i))) =
        (∑ i ∈ Finset.range n, c i • (tangent (t (i+1))-tangent (t i))) +
          s • (tangent (t 0)-tangent l) := by
  intro T C
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj hij
    cases i with
    | zero =>
      cases j with
      | zero => exact le_rfl
      | succ j => exact hl.trans (ht (Nat.zero_le _) (by simpa using hj) (Nat.zero_le _))
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact ht (by simpa using hi) (by simpa using hj) (Nat.le_of_succ_le_succ hij)
  · intro i hi
    cases i with
    | zero => exact hs
    | succ i => exact hc i (Nat.lt_of_succ_lt_succ hi)
  · rw [Finset.sum_range_succ']

/-- The clean initial force is in the unit disk even with a fractional
selection of the virtual chord. The actual isolated load needs only the
empty and full selections. -/
theorem initial_virtual_force_le {t : ℕ → ℝ} {c : ℕ → ℝ} {n : ℕ} {l s : ℝ}
    (ht : MonotoneOn t (Iic n)) (hl : l ≤ t 0) (hw : t n - l ≤ Real.pi/2)
    (hc : ∀ i < n, c i ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    ‖tangent l + (∑ i ∈ Finset.range n, c i • (tangent (t (i+1))-tangent (t i))) +
      s • (tangent (t 0)-tangent l)‖ ≤ 1 := by
  obtain ⟨hT,hC,hSum⟩ := extend_window ht hl hc hs
  have h := initial_arc_force_le hT hw hC
  rw [hSum] at h
  simpa only [add_assoc] using h

/-- The clean terminal force can absorb the opposite corner load by the
same virtual interval. -/
theorem terminal_virtual_force_le {t : ℕ → ℝ} {c : ℕ → ℝ} {n : ℕ} {l s : ℝ}
    (ht : MonotoneOn t (Iic n)) (hl : l ≤ t 0) (hw : t n - l ≤ Real.pi/2)
    (hc : ∀ i < n, c i ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    ‖tangent (t n) - (∑ i ∈ Finset.range n, c i • (tangent (t (i+1))-tangent (t i))) +
      s • (tangent l-tangent (t 0))‖ ≤ 1 := by
  obtain ⟨hT,hC,hSum⟩ := extend_window ht hl hc hs
  have h := terminal_arc_force_le hT hw hC
  rw [hSum] at h
  convert h using 2
  rw [← neg_sub (tangent (t 0)),smul_neg]
  abel

end Bellman.SO2.S27
