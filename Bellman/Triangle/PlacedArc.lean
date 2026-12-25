import Bellman.Triangle.Sagitta

open Set Bellman.SO2
noncomputable section
namespace Bellman.General

/-- The distance from the midpoint of a placed arc to its chord is attained
at the midpoint of the chord. The arc may have zero radius or width. -/
theorem placed_sagitta_midpoint (o v : ℂ) (a : ℝ) :
    Metric.infDist (arcAt o v 0) (segment ℝ (arcAt o v (-a)) (arcAt o v a)) =
      ‖v‖ * (1 - Real.cos a) := by
  let S := segment ℝ (arcAt o v (-a)) (arcAt o v a)
  have hn : S.Nonempty := ⟨_, left_mem_segment ℝ _ _⟩
  apply le_antisymm
  · have hm : chordPoint o v a (1/2) ∈ S := by
      change chordPoint o v a (1/2) ∈ segment ℝ (arcAt o v (-a)) (arcAt o v a)
      rw [segment_eq_image]
      exact ⟨1/2, by norm_num, rfl⟩
    apply (Metric.infDist_le_dist_of_mem hm).trans
    rw [projection, arcAt, cis_zero, dist_eq_norm, add_sub_add_left_eq_sub,
      ← mul_sub, norm_mul]
    have he : (1:ℂ) - ⟨Real.cos a, (2*(1/2:ℝ)-1)*Real.sin a⟩ =
        ((1-Real.cos a : ℝ) : ℂ) := by
      apply Complex.ext
      · change 1 - Real.cos a = 1 - Real.cos a
        rfl
      · change 0 - (2*(1/2:ℝ)-1)*Real.sin a = 0
        ring
    rw [he, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  · apply (Metric.le_infDist hn).mpr
    intro y hy
    change y ∈ segment ℝ (arcAt o v (-a)) (arcAt o v a) at hy
    rw [segment_eq_image] at hy
    obtain ⟨s,hs,rfl⟩ := hy
    exact peak o v a s

/-- Maximum distance to the chord, with the maximizing point at the
angular midpoint, for an arc of width at most pi. -/
theorem placed_sagitta_max (o v : ℂ) {a : ℝ} (ha : 0 ≤ a) (hp : a ≤ Real.pi/2) :
    (∀ t ∈ Icc (-a) a, Metric.infDist (arcAt o v t)
      (segment ℝ (arcAt o v (-a)) (arcAt o v a)) ≤ ‖v‖*(1-Real.cos a)) ∧
    (0 ∈ Icc (-a) a ∧ Metric.infDist (arcAt o v 0)
      (segment ℝ (arcAt o v (-a)) (arcAt o v a)) = ‖v‖*(1-Real.cos a)) := by
  refine ⟨?_,⟨by constructor <;> linarith, placed_sagitta_midpoint o v a⟩⟩
  intro t ht
  obtain ⟨s,hs,he⟩ := sagitta ha hp (abs_le.mpr ht) o v
  apply (Metric.infDist_le_dist_of_mem ?_).trans he
  rw [segment_eq_image]
  exact ⟨s,hs,rfl⟩

/-- Independent points on two placed arcs satisfy the four-endpoint bound. -/
theorem placed_two_arc_bound (o v p w : ℂ) {a b t u : ℝ}
    (ha : 0 ≤ a) (hp : a ≤ Real.pi/2) (ht : t ∈ Icc (-a) a)
    (hb : 0 ≤ b) (hq : b ≤ Real.pi/2) (hu : u ∈ Icc (-b) b) :
    dist (arcAt p w u) (arcAt o v t) ≤
      max (max (dist (arcAt p w (-b)) (arcAt o v (-a)))
        (dist (arcAt p w b) (arcAt o v (-a))))
        (max (dist (arcAt p w (-b)) (arcAt o v a))
        (dist (arcAt p w b) (arcAt o v a))) +
        (‖v‖*(2*a)^2+‖w‖*(2*b)^2)/8 := by
  apply two_arcs o v p w ha hp (abs_le.mpr ht) hb hq (abs_le.mpr hu)
  intro i hi j hj
  simp only [mem_insert_iff, mem_singleton_iff] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- The distance on two compact angular intervals attains its maximum. -/
theorem placed_two_arc_attains (o v p w : ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ z : ℝ × ℝ, z ∈ Icc (-a) a ×ˢ Icc (-b) b ∧
      IsMaxOn (fun q : ℝ × ℝ => dist (arcAt p w q.2) (arcAt o v q.1))
        (Icc (-a) a ×ˢ Icc (-b) b) z := by
  have hc : IsCompact (Icc (-a) a ×ˢ Icc (-b) b) := isCompact_Icc.prod isCompact_Icc
  have hn : (Icc (-a) a ×ˢ Icc (-b) b).Nonempty :=
    ⟨(0,0), ⟨⟨neg_nonpos.mpr ha,ha⟩,⟨neg_nonpos.mpr hb,hb⟩⟩⟩
  have hf : Continuous (fun q : ℝ × ℝ => dist (arcAt p w q.2) (arcAt o v q.1)) := by
    unfold arcAt cis
    fun_prop
  exact hc.exists_isMaxOn hn hf.continuousOn

end Bellman.General
