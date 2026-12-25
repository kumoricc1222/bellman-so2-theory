import Bellman.Triangle.Global
import Bellman.Calibration.Assignment
import Bellman.Calibration.Forces

open Set MeasureTheory Bellman.SO2 Bellman.Calibration
noncomputable section
namespace Bellman.General.Forest
variable (T : Forest)

def source (q : ℂ) : Fin 3 → ℂ := ![q*T.u,q*T.v,q*T.w]
theorem sum_source (q : ℂ) : ∑ j, T.source q j = 0 := by
  simp only [source,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,add_zero,← add_assoc,← mul_add,T.balance,mul_zero]

theorem sum_support (q : ℂ) (S : Set ℂ) :
    ∑ j, support S (T.source q j) = T.phi S q := by
  simp only [source,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,add_zero,← add_assoc,phi]

/-- One measure and one splitting for the whole traversal. The support condition
is imposed at every source, including simultaneous contacts. -/
def Certified (M : ℝ) (xs : List ℂ) : Prop :=
  ∃ (n : ℕ) (x : ℕ → ℂ), xs = (List.range (n+1)).map x ∧
  ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ M ≤ μ.real univ ∧
    (∀ᵐ q ∂μ, ‖q‖ = 1) ∧
  ∃ a : ℂ → Fin 3 → Fin (n+1) → ℝ,
    (∀ j i, Measurable (fun q => a q j i)) ∧
    (∀ q j i, 0 ≤ a q j i) ∧
    (∀ q j, ∑ i, a q j i = 1) ∧
    (∀ q j i, a q j i ≠ 0 → dot (T.source q j) (x i.val) =
      support (nodes xs) (T.source q j)) ∧
    ∀ k < n, ‖∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter
      (fun i => i.val ≤ k), ∫ q, assigned (T.source q) (a q) i ∂μ‖ ≤ 1

theorem certified_bound {M : ℝ} {xs : List ℂ} (h : T.Certified M xs) :
    M*T.m (nodes xs) ≤ chainLength xs := by
  obtain ⟨n,x,hx,μ,hf,hm,hu,a,ha,hn,hs,hp,hk⟩ := h
  letI : IsFiniteMeasure μ := hf
  have e : (nodes xs).Nonempty := by
    refine ⟨x 0,?_⟩
    rw [hx]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.zero_lt_succ _),rfl⟩
  have b : ∀ᵐ q ∂μ, T.m (nodes xs) ≤ ∑ j, support (nodes xs) (T.source q j) := by
    filter_upwards [hu] with q hq
    rw [sum_support]
    exact (T.le_m (compact_nodes xs) e _).mp le_rfl q hq
  have ha1 (q : ℂ) (j : Fin 3) (i : Fin (n+1)) : a q j i ≤ 1 := by
    rw [← hs q j]
    exact Finset.single_le_sum (fun k _ => hn q j k) (Finset.mem_univ i)
  have hg (j : Fin 3) : Integrable (fun q => T.source q j) μ := by
    have g (w : ℂ) : Integrable (fun q : ℂ => q*w) μ := by
      apply Integrable.mono' (integrable_const ‖w‖) (by fun_prop)
      filter_upwards [hu] with q hq
      simp [norm_mul,hq]
    fin_cases j
    exact g T.u
    exact g T.v
    exact g T.w
  have hi := assigned_integrable T.source a hg ha hn ha1
  have work := assigned_measure_bound (μ := μ) x n (fun i : Fin (n+1) => i.val)
    T.source a (fun q j => support (nodes xs) (T.source q j)) hs T.sum_source hp hi
    (fun i => Nat.le_of_lt_succ i.isLt) hk _ b
  rw [← chainLength_range_map,← hx] at work
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hm (T.nonneg (compact_nodes xs) e)).trans work

def CalibrationAt (M : ℝ) := ∀ xs, full (convexHull ℝ (nodes xs)) → shortest xs →
  T.Certified M xs

theorem calibration_bound {M : ℝ} (h : T.CalibrationAt M) : T.FiniteBound M :=
  fun xs f s => T.certified_bound (h xs f s)

theorem dual {M : ℝ} (hm : 0 ≤ M) (h : T.CalibrationAt M) : T.R*M ≤ T.E :=
  T.lower_E hm (T.calibration_bound h)

theorem global_optimality {M : ℝ} (hm : 0 ≤ M) (h : T.CalibrationAt M)
    (η : Curve) (hη : Rectifiable η) (hp : 0 < T.m (range η)) :
    (T.R*M ≤ T.E ∧ T.E ≤ T.R*(length η).toReal/T.m (range η)) ∧
    (M = (length η).toReal/T.m (range η) →
      let γ := scale (T.R/T.m (range η)) η
      T.E = T.R*M ∧ Rectifiable γ ∧ T.escapes (range γ) ∧
      (length γ).toReal = T.E ∧
      ∀ ξ : Curve, Rectifiable ξ → T.escapes (range ξ) → length γ ≤ length ξ) :=
  ⟨T.sandwich hm (T.calibration_bound h) η hη hp,
    T.optimal hm (T.calibration_bound h) η hη hp⟩
end Bellman.General.Forest
