import Bellman.Specialization.AngleChord

open Set Bellman.SO2 Bellman.General Bellman.Analysis Filter Topology
open scoped Real
noncomputable section
namespace Bellman.Specialization

theorem width_circle_bound : 1 / π ≤ D₀ := by
  have hr : Rectifiable unitCircumference := by
    unfold Rectifiable; rw [unitCircumference_length]; exact ENNReal.one_ne_top
  have b := width_ratio unitCircumference hr
  obtain ⟨q,hq,eq,_⟩ := width_min (isCompact_range unitCircumference.continuous)
    (range_nonempty _)
  rw [← eq,breadth,unitCircumference_support,unitCircumference_support,norm_neg,hq,
    unitCircumference_length,ENNReal.toReal_one,one_mul] at b
  exact le_trans (le_of_eq (by ring)) b

theorem angle_circle_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (π/4)) :
    (1 + Real.cos t + Real.sin t) / (2 * π) ≤ angleScore t := by
  obtain ⟨a,b,_⟩ := angle_parameters ht
  rcases ht.1.eq_or_lt with h|h
  · subst t; rw [angleScore_zero,Real.cos_zero,Real.sin_zero]
    exact le_trans (le_of_eq (by ring)) width_circle_bound
  have bp := Real.sin_pos_of_pos_of_lt_pi h (by linarith [ht.2,Real.pi_pos])
  rw [angleScore_of_pos a bp]
  have p := (right a bp).circle_lower_bound
  obtain ⟨u,v,w,_⟩ := normals a bp
  rw [Forest.perimeter,u,v,w,normal_norm (Real.cos_sq_add_sin_sq t),norm_smul,norm_smul,
    norm_neg,norm_neg,norm_one,Complex.norm_I,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos a,abs_of_pos bp] at p
  exact le_trans (le_of_eq (by ring)) p

theorem reciprocal_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (π/4)) :
    |1 / angleScore t - 1 / D₀| ≤ 4 * π^2 * Real.sqrt 2 * t := by
  obtain ⟨a,b,_⟩ := angle_parameters ht
  have p := Real.pi_pos
  have lo : 1/(2*π) ≤ angleScore t :=
    (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans (angle_circle_bound ht)
  have q := lt_of_lt_of_le (by positivity : 0 < 1/(2*π)) lo
  have lo' : 1/(2*π) ≤ D₀ := (one_div_le_one_div_of_le p (by linarith)).trans width_circle_bound
  have z := angleScore_lipschitz ht (show (0:ℝ) ∈ Icc 0 (π/4) from ⟨le_rfl,by positivity⟩)
  rw [angleScore_zero,sub_zero,abs_of_nonneg ht.1] at z
  have d := D₀_pos
  rw [show 1 / angleScore t - 1 / D₀ = (D₀-angleScore t)/(angleScore t*D₀) by
        field_simp,abs_div,abs_of_pos (mul_pos q d),abs_sub_comm,div_le_iff₀ (mul_pos q d)]
  apply z.trans
  calc
    _ = 4 * π^2 * Real.sqrt 2 * t * (1/(2*π) * (1/(2*π))) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul lo lo' (by positivity) q.le)
      (by have := ht.1; positivity)

theorem arcsin_sqrt_bound {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    |Real.arcsin (Real.sqrt z)| ≤ π/2 * Real.sqrt z := by
  have h := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg z)
  have a := Real.mul_le_sin h (Real.arcsin_le_pi_div_two _)
  have b : Real.sqrt z ≤ 1 := by nlinarith [Real.sq_sqrt hz]
  rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg z]) b,div_mul_eq_mul_div,
    div_le_iff₀ Real.pi_pos] at a
  rw [abs_of_nonneg h]
  linarith

theorem arcsin_sqrt_asymptotic :
    (fun z => Real.arcsin (Real.sqrt z)) =O[𝓝[>] 0] (fun z => Real.sqrt z) := by
  apply Asymptotics.IsBigO.of_bound (π/2)
  filter_upwards [near_zero] with z h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact arcsin_sqrt_bound h.1.le (by linarith [h.2.1])

theorem threshold_error {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    |legA z * legB z - Real.sqrt z| ≤ z * Real.sqrt z := by
  have a : 0 ≤ legA z := Real.sqrt_nonneg _
  have b := legA_sq hu
  have h : |legA z - 1| ≤ z := by
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg a (show 0 ≤ 1-legA z by nlinarith)]
  unfold legB
  rw [← sub_one_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)

theorem threshold_asymptotic :
    (fun z => legA z * legB z - Real.sqrt z) =O[𝓝[>] 0] (fun z => z * Real.sqrt z) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [near_zero] with z h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_nonneg (mul_nonneg h.1.le
    (Real.sqrt_nonneg _))]
  exact threshold_error h.1.le (by linarith [h.2.1])

theorem oldScore_zero (S : Set ℂ) : oldScore 0 S = width S := by
  simp only [oldScore,legA,legB,sub_zero,Real.sqrt_one,Real.sqrt_zero,width]
  rw [show supportCost 1 0 S = breadth S from funext (zero_cost S)]

theorem closed_angle_maximum {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (π/4)) :
    ∃ γ ∈ normalized, oldScore (Real.sin t ^ 2) (range γ) = angleScore t ∧
      ∀ η ∈ normalized, oldScore (Real.sin t ^ 2) (range η) ≤ angleScore t := by
  rcases ht.1.eq_or_lt with h0|hp
  · subst t
    simp only [Real.sin_zero,zero_pow (by decide : 2 ≠ 0),oldScore_zero,angleScore_zero]
    exact maximum_width
  obtain ⟨a,_,u,ea,eb⟩ := angle_parameters ht
  have b := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [ht.2,Real.pi_pos])
  have ec : triangle (Real.sin t^2) (by positivity) u = right a b := by
    unfold triangle
    simp only [right,ea,eb]
  have eq (γ : Curve) : oldScore (Real.sin t ^ 2) (range γ) = (right a b).m (range γ) := by
    rw [← score_transfer (by positivity) u (isCompact_range γ.continuous) (range_nonempty _),ec]
  simp_rw [eq,angleScore_of_pos a b]
  exact (right a b).maximum

theorem closed_angle_minimum {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (π/4)) (γ : Curve) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ supportCost (Real.cos t) (Real.sin t) (range γ) q =
      oldScore (Real.sin t ^ 2) (range γ) ∧ ∀ n : ℂ, ‖n‖ = 1 →
      oldScore (Real.sin t ^ 2) (range γ) ≤ supportCost (Real.cos t) (Real.sin t) (range γ) n := by
  obtain ⟨_,_,_,a,b⟩ := angle_parameters ht
  let f := supportCost (Real.cos t) (Real.sin t) (range γ)
  have c := support_cont (isCompact_range γ.continuous) (range_nonempty _)
  have hf : Continuous f := by
    unfold f supportCost
    exact ((continuous_const.mul (c.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (c.comp (continuous_const.mul continuous_id)))).add c
  have ne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1,by simp⟩
  obtain ⟨_,hg⟩ := ((isCompact_sphere (0 : ℂ) 1).image hf).exists_isLeast (ne.image _)
  obtain ⟨q,hq,rfl⟩ := hg.1
  rw [oldScore,a,b]
  exact ⟨q,by simpa using hq,hg.csInf_eq.symm,fun r hr => by
    rw [hg.csInf_eq]; exact hg.2 (mem_image_of_mem _ (by simpa using hr))⟩

theorem closed_score_sine {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) (π/4))
    (hu : u ∈ Icc (0 : ℝ) (π/4)) {γ : Curve} (hg : γ ∈ normalized) :
    |oldScore (Real.sin t ^ 2) (range γ) - oldScore (Real.sin u ^ 2) (range γ)| ≤
      |Real.sin (t-u)| := by
  obtain ⟨q,hq,eq,bq⟩ := closed_angle_minimum ht γ
  obtain ⟨r,hr,er,br⟩ := closed_angle_minimum hu γ
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (angle_cost_sine hg hq ht hu),
    abs_le.mp (angle_cost_sine hg hr ht hu),bq r hr,br q hq]

theorem angleScore_sine {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) (π/4))
    (hu : u ∈ Icc (0 : ℝ) (π/4)) :
    |angleScore t - angleScore u| ≤ |Real.sin (t-u)| := by
  obtain ⟨γ,hg,eq,bg⟩ := closed_angle_maximum ht
  obtain ⟨η,he,ee,be⟩ := closed_angle_maximum hu
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (closed_score_sine ht hu hg),
    abs_le.mp (closed_score_sine ht hu he),bg η he,be γ hg]

theorem value_continuousOn : ContinuousOn value (Ioc (0 : ℝ) (1/2)) := by
  rw [continuousOn_iff_continuous_restrict]
  let F (z : Ioc (0 : ℝ) (1/2)) := triangle z z.property.1 z.property.2
  have eq : (Ioc (0 : ℝ) (1/2)).restrict value = fun z => (F z).E := by
    funext z
    exact dif_pos ⟨z.property.1,z.property.2⟩
  rw [eq]
  apply Forest.continuous_E
  · exact continuous_const
  · change Continuous (fun z : Ioc (0 : ℝ) (1/2) => (⟨legA z,0⟩ : ℂ))
    simp only [show ∀ a : ℝ, (⟨a,0⟩ : ℂ) = a from fun _ => rfl,legA]
    fun_prop
  · change Continuous (fun z : Ioc (0 : ℝ) (1/2) => (⟨0,legB z⟩ : ℂ))
    simp only [show ∀ a : ℝ, (⟨0,a⟩ : ℂ) = a * Complex.I from fun a =>
      by apply Complex.ext <;> simp,legB]
    fun_prop

/-- This statement includes the identically zero sequence and arbitrary
interleavings of degenerate and nondegenerate angles. -/
theorem closed_strip_limit {t : ℕ → ℝ} {γ : ℕ → Curve} {η : Curve}
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) (π/4)) (h : Tendsto t atTop (𝓝 0))
    (hn : ∀ i, γ i ∈ normalized)
    (hm : ∀ i, oldScore (Real.sin (t i)^2) (range (γ i)) = angleScore (t i))
    (lim : Tendsto γ atTop (𝓝 η)) : η ∈ normalized ∧ width (range η) = D₀ ∧
      (length η).toReal = 1 := by
  have e := compact_normalized.isClosed.mem_of_tendsto lim (Eventually.of_forall hn)
  have w : width (range η) = D₀ := by
    apply tendsto_nhds_unique (width_continuous.continuousAt.tendsto.comp lim)
    rw [tendsto_iff_dist_tendsto_zero]
    have s : Tendsto (fun i => 4 * Real.sin (t i)) atTop (𝓝 0) := by
      simpa using (Real.continuous_sin.continuousAt.tendsto.comp h).const_mul (4 : ℝ)
    apply squeeze_zero (fun _ => dist_nonneg) _ s
    intro i
    simp only [Function.comp_apply,Real.dist_eq]
    have m := hm i
    rcases (ht i).1.eq_or_lt with h0|hp
    · rw [← h0,Real.sin_zero,zero_pow (by decide : 2 ≠ 0),oldScore_zero,angleScore_zero] at m
      rw [m,sub_self,abs_zero,← h0,Real.sin_zero,mul_zero]
    obtain ⟨a,_,u,ea,eb⟩ := angle_parameters (ht i)
    have b := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [(ht i).2,Real.pi_pos])
    have ec : triangle (Real.sin (t i)^2) (by positivity) u = right a b := by
      unfold triangle
      simp only [right,ea,eb]
    rw [← score_transfer (by positivity) u (isCompact_range (γ i).continuous)
      (range_nonempty _),ec,angleScore_of_pos a b] at m
    have x := thin_score a b (Real.cos_sq_add_sin_sq _) (hn i)
    have y := thin_D a b (Real.cos_sq_add_sin_sq _)
    rw [abs_le]
    constructor <;> linarith [abs_le.mp x,abs_le.mp y]
  have d := width_ratio η (normalized_rect e)
  rw [w] at d
  exact ⟨e,w,le_antisymm (normalized_real e)
    ((mul_le_mul_right D₀_pos).mp (by simpa using d))⟩

end Bellman.Specialization
