import Bellman.Calibration.Measure

open MeasureTheory
open scoped BigOperators ENNReal
namespace Bellman.Calibration
open Bellman.SO2

private theorem dot_finset_left {ι : Type*} (s : Finset ι) (v : ι → ℂ) (x : ℂ) :
    dot (∑ i ∈ s, v i) x = ∑ i ∈ s, dot (v i) x := by
  rw [dot_comm, dot_sum_right]
  exact Finset.sum_congr rfl fun i _ => dot_comm _ _

/-- Split each of three source vectors among genuine support contacts. -/
noncomputable def assigned {ι : Type*} (g : Fin 3 → ℂ)
    (a : Fin 3 → ι → ℝ) (i : ι) : ℂ := ∑ j, a j i • g j

theorem assigned_balance {ι : Type*} [Fintype ι] (g : Fin 3 → ℂ)
    (a : Fin 3 → ι → ℝ) (ha : ∀ j, ∑ i, a j i = 1) (hg : ∑ j, g j = 0) :
    ∑ i, assigned g a i = 0 := by
  classical
  simp only [assigned]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ha, one_smul, hg]

theorem assigned_work {ι : Type*} [Fintype ι] (g : Fin 3 → ℂ)
    (a : Fin 3 → ι → ℝ) (x : ι → ℂ) (h : Fin 3 → ℝ)
    (ha : ∀ j, ∑ i, a j i = 1)
    (hs : ∀ j i, a j i ≠ 0 → dot (g j) (x i) = h j) :
    (∑ i, dot (assigned g a i) (x i)) = ∑ j, h j := by
  classical
  simp only [assigned, dot_finset_left, smul_dot]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ i, a j i * h j := Finset.sum_congr rfl fun i _ => by
      by_cases hz : a j i = 0
      · simp [hz]
      · rw [hs j i hz]
    _ = _ := by rw [← Finset.sum_mul, ha, one_mul]

/-- Integrate a measurable legal splitting, including ties and repeated
    contacts. Integrability is required for each assigned force. -/
theorem assigned_measure_bound {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Fintype ι]
    (x : ℕ → ℂ) (n : ℕ) (visit : ι → ℕ)
    (g : Ω → Fin 3 → ℂ) (a : Ω → Fin 3 → ι → ℝ)
    (h : Ω → Fin 3 → ℝ)
    (ha : ∀ ω j, ∑ i, a ω j i = 1)
    (hg : ∀ ω, ∑ j, g ω j = 0)
    (hs : ∀ ω j i, a ω j i ≠ 0 → dot (g ω j) (x (visit i)) = h ω j)
    (hf : ∀ i, Integrable (fun ω => assigned (g ω) (a ω) i) μ)
    (hv : ∀ i, visit i ≤ n)
    (hp : ∀ k < n, ‖∑ i ∈ (Finset.univ : Finset ι).filter
      (fun i => visit i ≤ k), ∫ ω, assigned (g ω) (a ω) i ∂μ‖ ≤ 1)
    (m : ℝ) (hm : ∀ᵐ ω ∂μ, m ≤ ∑ j, h ω j) :
    m * μ.real Set.univ ≤ ∑ k ∈ Finset.range n, ‖x (k+1)-x k‖ := by
  apply measure_force_bound x n visit (fun i ω => assigned (g ω) (a ω) i)
    hf hv _ hp m _
  · filter_upwards [] with ω
    exact assigned_balance _ _ (ha ω) (hg ω)
  · filter_upwards [hm] with ω hω
    rwa [assigned_work _ _ _ _ (ha ω) (hs ω)]

/-- Bounded measurable fractions preserve integrability of the source. -/
theorem assigned_integrable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (g : Ω → Fin 3 → ℂ) (a : Ω → Fin 3 → ι → ℝ)
    (hg : ∀ j, Integrable (fun ω => g ω j) μ)
    (ha : ∀ j i, Measurable (fun ω => a ω j i))
    (ha0 : ∀ ω j i, 0 ≤ a ω j i) (ha1 : ∀ ω j i, a ω j i ≤ 1) (i : ι) :
    Integrable (fun ω => assigned (g ω) (a ω) i) μ := by
  classical
  unfold assigned
  apply integrable_finset_sum
  intro j _
  have h : MemLp (fun ω => a ω j i) ∞ μ :=
    memLp_top_of_bound (ha j i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ha0 ω j i)]
        exact ha1 ω j i)
  exact (hg j).smul_of_top_right h
end Bellman.Calibration


