import Bellman.Triangle.GridExistence

open Set MeasureTheory Filter Topology Bellman.SO2
noncomputable section
namespace Bellman.General.Forest

/-- Every common measure certificate, including the zero measure, admits
finite certificates whose guaranteed masses tend to the original target.
The approximants need not attain the limiting mass. -/
theorem Certified.finite_limit {T : Forest} {M : ℝ} {xs : List ℂ}
    (cert : T.Certified M xs) :
    ∃ m : ℕ → ℝ, Tendsto m atTop (𝓝 M) ∧ ∀ k, T.FinitelyCertified (m k) xs := by
  obtain ⟨n,x,hx,μ,hf,hm,hu,a,ha,hn,hs,hp,hk⟩ := cert
  letI : IsFiniteMeasure μ := hf
  by_cases hz : μ = 0
  · refine ⟨fun _ => M,tendsto_const_nhds,fun _ =>
      ⟨n,x,hx,μ,hf,⟨∅,by simp [hz]⟩,hm,hu,a,ha,hn,hs,hp,hk⟩⟩
  letI : NeZero μ := ⟨hz⟩
  let d := fun k : ℕ => 1 / ((k:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let e := fun k => T.perimeter * μ.real univ * d k
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul (T.perimeter * μ.real univ)
  refine ⟨fun k => (1 + e k)⁻¹ * M,normalize_tendsto (v := M)
    (w := fun _ => M) tendsto_const_nhds he,fun k => ?_⟩
  obtain ⟨_,_,_,_,_,h⟩ := T.finite_grid_exists_finitelyCertified x xs hx M μ hu hm
    a ha hn hs hp hk (show 0 < d k from by unfold d; positivity)
  exact h

/-- Pass the lower bound to the limit separately on each shortest
traversal. Neither a uniform grid nor attainment in the finite class is needed. -/
theorem grid_limit_lower (T : Forest) {M : ℝ} (hm : 0 ≤ M)
    (cert : ∀ xs, full (convexHull ℝ (nodes xs)) → shortest xs →
      ∃ m : ℕ → ℝ, Tendsto m atTop (𝓝 M) ∧ ∀ k, T.FinitelyCertified (m k) xs) :
    T.R*M ≤ T.E := by
  apply T.lower_E hm
  intro xs f s
  obtain ⟨m,h,c⟩ := cert xs f s
  exact le_of_tendsto (h.mul_const (T.m (nodes xs)))
    (Eventually.of_forall fun k => T.certified_bound (c k).toCertified)

end Bellman.General.Forest
