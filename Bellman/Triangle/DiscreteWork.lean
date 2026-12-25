import Bellman.Triangle.GridExistence
import Bellman.Calibration.DiscreteSharp

open Set MeasureTheory Bellman.SO2 Bellman.Calibration
noncomputable section
namespace Bellman.General

/-- Tails use only strictly later visits. This includes repeated points
and allows any number of sources to be assigned to one visit. -/
theorem finite_tail_work {ι : Type*} [Fintype ι] (n : ℕ) (x : ℕ → ℂ)
    (visit : ι → ℕ) (W : ι → ℂ) (h : ∀ i, visit i ≤ n) (bal : ∑ i, W i = 0) :
    (∑ i, dot (W i) (x (visit i))) = ∑ k : Fin n,
      dot (∑ i ∈ Finset.univ.filter (fun i => k.val < visit i), W i)
        (x (k.val+1) - x k.val) := by
  classical
  have sum (s : Finset ι) (z : ℂ) : dot (∑ i ∈ s, W i) z = ∑ i ∈ s, dot (W i) z := by
    rw [dot_comm,dot_sum_right]
    exact Finset.sum_congr rfl (fun _ _ => dot_comm _ _)
  let D := fun k => x (k+1)-x k
  have telescopes (i : ι) :
      (∑ k ∈ Finset.range n, if k < visit i then dot (W i) (D k) else 0) =
        dot (W i) (x (visit i) - x 0) := by
    have e : (Finset.range n).filter (fun k => k < visit i) = Finset.range (visit i) := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_range]
      exact and_iff_right_of_imp (fun hk => hk.trans_le (h i))
    rw [← Finset.sum_filter,e]
    simp only [D,dot_sub]
    exact Finset.sum_range_sub (fun j => dot (W i) (x j)) (visit i)
  calc
    _ = ∑ i, dot (W i) (x (visit i) - x 0) := by
      simp_rw [dot_sub]
      rw [Finset.sum_sub_distrib,← sum,bal,dot_comm 0,dot_zero,sub_zero]
    _ = ∑ k ∈ Finset.range n, dot (∑ i ∈ Finset.univ.filter
        (fun i => k < visit i), W i) (D k) := by
      simp_rw [← telescopes]
      rw [Finset.sum_comm]
      simp_rw [sum,Finset.sum_filter]
    _ = _ := (Fin.sum_univ_eq_sum_range (fun k => dot (∑ i ∈ Finset.univ.filter
        (fun i => k < visit i), W i) (D k)) n).symm

/-- True zero steps do not require a bound on their assigned force.
Only the auxiliary test vector is set to zero in the proof. -/
theorem virtual_discrete_sharp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (φ : Ω → ℝ) (m C : ℝ) (q d : ι → ℂ)
    (hc : 0 ≤ C) (hi : Integrable φ μ) (lower : ∀ᵐ w ∂μ, m ≤ φ w)
    (hq : ∀ i, d i ≠ 0 → ‖q i‖ ≤ C)
    (work : (∫ w, φ w ∂μ) = ∑ i, dot (q i) (d i)) :
    m * μ.real univ = C * ∑ i, ‖d i‖ ↔
      (∀ᵐ w ∂μ, φ w = m) ∧
      (0 < C → ∀ i, d i ≠ 0 → q i = C • (‖d i‖⁻¹ • d i)) := by
  classical
  let Q := fun i => if d i = 0 then 0 else q i
  have b (i) : ‖Q i‖ ≤ C := by
    by_cases h : d i = 0
    · simpa [Q,h] using hc
    · simpa [Q,h] using hq i h
  have hw : (∫ w, φ w ∂μ) = ∑ i, dot (Q i) (d i) := by
    rw [work]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : d i = 0 <;> simp [Q,h]
  rw [discrete_sharp μ φ m C Q d hi lower b hw]
  exact and_congr_right fun _ => ⟨fun h a i k => by simpa [Q,k] using h a i k,
    fun h a i k => by simpa [Q,k] using h a i k⟩

theorem sharp_strict_step {q d : ℂ} {C : ℝ} (hc : 0 < C) (hs : ‖q‖ < C)
    (eq : d ≠ 0 → q = C • (‖d‖⁻¹ • d)) : d = 0 := by
  by_contra hd
  rw [eq hd,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hc,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hd)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd),
    mul_one] at hs
  exact lt_irrefl _ hs

namespace Forest

/-- Actual legal allocations give the integrable support sum, zero net
force and the exact chronological work identity used by discrete sharpness. -/
theorem assigned_tail_work (T : Forest) {n : ℕ} (x : ℕ → ℂ) (S : Set ℂ)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hu : ∀ᵐ q ∂μ, ‖q‖ = 1)
    (a : ℂ → Fin 3 → Fin (n+1) → ℝ)
    (ha : ∀ j i, Measurable (fun q => a q j i))
    (hn : ∀ q j i, 0 ≤ a q j i) (hs : ∀ q j, ∑ i, a q j i = 1)
    (hp : ∀ q j i, a q j i ≠ 0 → dot (T.source q j) (x i.val) = support S (T.source q j)) :
    let W := fun i => ∫ q, assigned (T.source q) (a q) i ∂μ
    Integrable (T.phi S) μ ∧ (∑ i, W i) = 0 ∧
    (∫ q, T.phi S q ∂μ) = ∑ k : Fin n,
      dot (∑ i ∈ Finset.univ.filter (fun i : Fin (n+1) => k.val < i.val), W i)
        (x (k.val+1) - x k.val) := by
  let W := fun i => ∫ q, assigned (T.source q) (a q) i ∂μ
  have ha1 (q : ℂ) (j : Fin 3) (i : Fin (n+1)) : a q j i ≤ 1 := by
    rw [← hs q j]
    exact Finset.single_le_sum (fun k _ => hn q j k) (Finset.mem_univ i)
  have hi := assigned_integrable T.source a (T.integrable_source_comp id measurable_id hu)
    ha hn ha1
  have bal : (∑ i, W i) = 0 := by
    unfold W
    rw [← integral_finset_sum _ (fun i _ => hi i)]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall
      fun q => assigned_balance _ _ (hs q) (T.sum_source q))
  have eq : T.phi S = fun q => ∑ i, dot (assigned (T.source q) (a q) i) (x i.val) := by
    funext q
    exact (T.sum_support q S).symm.trans (assigned_work _ _ (fun i : Fin (n+1) => x i.val)
      (fun j => support S (T.source q j)) (hs q) (hp q)).symm
  have iw (i : Fin (n+1)) : Integrable
      (fun q => dot (assigned (T.source q) (a q) i) (x i.val)) μ := by
    simpa only [dot_comm (assigned _ _ _),dot_eq_re] using
      ((hi i).const_mul (star (x i.val))).re
  refine ⟨by rw [eq]; exact integrable_finset_sum _ (fun i _ => iw i),bal,?_⟩
  rw [eq,integral_finset_sum _ (fun i _ => iw i),
    ← finite_tail_work n x (fun i : Fin (n+1) => i.val) W (fun i => Nat.le_of_lt_succ i.isLt) bal]
  apply Finset.sum_congr rfl
  intro i _
  rw [dot_comm (W i),dot_integral_right _ _ (hi i)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => dot_comm _ _)

end Forest
end Bellman.General

