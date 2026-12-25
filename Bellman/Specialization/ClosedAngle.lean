import Bellman.Specialization.Limit

open Bellman.SO2 Bellman.General Set Filter Topology
noncomputable section
namespace Bellman.Specialization

/-- The angle score uses the minimum-width value at the thin endpoint. -/
def angleScore (θ : ℝ) : ℝ :=
  if h : 0 < Real.cos θ ∧ 0 < Real.sin θ then (right h.1 h.2).D else D₀

theorem angleScore_of_pos {θ : ℝ} (ha : 0 < Real.cos θ) (hb : 0 < Real.sin θ) :
    angleScore θ = (right ha hb).D := by
  simp [angleScore, ha, hb]

theorem angleScore_zero : angleScore 0 = D₀ := by simp [angleScore]

private theorem angle_pos {θ : ℝ} (h : θ ∈ Ioo (0 : ℝ) (Real.pi/2)) :
    0 < Real.cos θ ∧ 0 < Real.sin θ :=
  ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, h.1], h.2⟩,
    Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [Real.pi_pos, h.2])⟩

theorem angleScore_tendsto_zero : Tendsto angleScore (𝓝[>] (0 : ℝ)) (𝓝 D₀) := by
  have hs : Tendsto (fun θ : ℝ => 2 * Real.sin θ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun θ : ℝ => 2 * Real.sin θ) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hs
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos Real.pi_pos))] with θ hθ hθ'
  obtain ⟨ha,hb⟩ := angle_pos ⟨hθ,hθ'⟩
  rw [Real.dist_eq, angleScore_of_pos ha hb]
  exact thin_D ha hb (by nlinarith [Real.sin_sq_add_cos_sq θ])

/-- The sharp angle estimate extends to the thin endpoint by the width limit. -/
theorem angleScore_lipschitz {θ φ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (Real.pi/4))
    (hφ : φ ∈ Icc (0 : ℝ) (Real.pi/4)) :
    |angleScore θ - angleScore φ| ≤ Real.sqrt 2 * |θ-φ| := by
  have pos {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (Real.pi/4)) :
      0 < Real.cos x ∧ 0 < Real.sin x :=
    angle_pos ⟨hx.1, by linarith [Real.pi_pos, hx.2]⟩
  have at_zero {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (Real.pi/4)) :
      |angleScore x - D₀| ≤ Real.sqrt 2 * |x-0| := by
    obtain ⟨ha,hb⟩ := pos hx
    have ev : ∀ᶠ y : ℝ in 𝓝[>] 0, y ∈ Ioo 0 (Real.pi/2) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos Real.pi_pos))] with y hy hy'
      exact ⟨hy,hy'⟩
    have lim₁ : Tendsto (fun y : ℝ => |angleScore x - angleScore y|)
        (𝓝[>] 0) (𝓝 |angleScore x - D₀|) :=
      (tendsto_const_nhds.sub angleScore_tendsto_zero).abs
    have lim₂ : Tendsto (fun y : ℝ => Real.sqrt 2 * |x-y|)
        (𝓝[>] 0) (𝓝 (Real.sqrt 2 * |x-0|)) := by
      have hc : Continuous (fun y : ℝ => Real.sqrt 2 * |x-y|) := by fun_prop
      exact hc.continuousAt.continuousWithinAt.tendsto
    apply le_of_tendsto_of_tendsto lim₁ lim₂
    filter_upwards [ev] with y hy
    obtain ⟨hc,hd⟩ := angle_pos hy
    rw [angleScore_of_pos ha hb, angleScore_of_pos hc hd]
    exact angle_lipschitz x y ha hb hc hd
  by_cases ht : θ = 0
  · subst θ
    by_cases hp : φ = 0
    · subst φ
      simp
    · rw [angleScore_zero, abs_sub_comm D₀, abs_sub_comm (0:ℝ)]
      exact at_zero ⟨lt_of_le_of_ne hφ.1 (Ne.symm hp),hφ.2⟩
  · have ht' : θ ∈ Ioc (0 : ℝ) (Real.pi/4) := ⟨lt_of_le_of_ne hθ.1 (Ne.symm ht),hθ.2⟩
    by_cases hp : φ = 0
    · subst φ
      simpa [angleScore_zero] using at_zero ht'
    · have hp' : φ ∈ Ioc (0 : ℝ) (Real.pi/4) := ⟨lt_of_le_of_ne hφ.1 (Ne.symm hp),hφ.2⟩
      obtain ⟨ha,hb⟩ := pos ht'
      obtain ⟨hc,hd⟩ := pos hp'
      rw [angleScore_of_pos ha hb, angleScore_of_pos hc hd]
      exact angle_lipschitz θ φ ha hb hc hd

theorem angleScore_continuousOn : ContinuousOn angleScore (Icc (0 : ℝ) (Real.pi/4)) := by
  have h : LipschitzOnWith ⟨Real.sqrt 2, by positivity⟩ angleScore
      (Icc (0 : ℝ) (Real.pi/4)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist (angleScore x) (angleScore y) ≤ Real.sqrt 2 * dist x y
    simpa only [Real.dist_eq] using angleScore_lipschitz hx hy
  exact h.continuousOn

end Bellman.Specialization

