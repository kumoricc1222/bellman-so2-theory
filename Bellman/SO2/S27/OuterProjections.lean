import Bellman.SO2.S28.ArcProjections
import Bellman.SO2.S27.Candidate
import Bellman.SO2.S28.Support

namespace Bellman.SO2.S27
open Set

private theorem dot_cis_cis (u v : ℝ) : dot (cis u) (cis v) = Real.cos (u-v) := by
  simp only [dot,cis_re,cis_im,Real.cos_sub]

private theorem dot_tangent_cis (p u : ℝ) : dot (tangent p) (cis u) = Real.sin (u-p) := by
  simp only [dot,tangent_re,tangent_im,cis_re,cis_im,Real.sin_sub]
  ring

/-- Bounds for the enlarged angular interval including the corner chord. -/
structure OuterAngles (l p q θ : ℝ) : Prop where
  start : -(Real.pi/2) ≤ l
  entry : l ≤ p
  ordered : p ≤ q
  stop : q ≤ 0
  theta : 0 ≤ θ
  actual_width : q-p ≤ θ
  total_width : θ+(q-l) ≤ Real.pi/2


/-- The candidate's full angular sector meets the projection hypotheses on
all of S27, including both endpoint parameters. -/
theorem outerAngles_branch (z : Icc (1/4 : ℝ) S28.e27) :
    let l := (branchAngles z).1
    let p := entryAngle z l
    let q := (branchAngles z).2
    OuterAngles l p q (S28.theta z) ∧ -S28.theta z ≤ p := by
  obtain ⟨hθ,h₁,h₂,h₃,h₄⟩ := branch_angle_constraints z
  change OuterAngles (branchAngles z).1 (-2*Real.arcsin (legB z)-(branchAngles z).1)
    (branchAngles z).2 (Real.arcsin (legB z)) ∧
      -Real.arcsin (legB z) ≤ -2*Real.arcsin (legB z)-(branchAngles z).1
  refine ⟨⟨?_,?_,h₃,h₄.le,?_,?_,?_⟩,?_⟩ <;>
    linarith only [hθ,h₁,h₂,h₄,Real.pi_pos]

noncomputable def inwardSlope (l p q θ : ℝ) : ℝ :=
  min (Real.cos (θ+q-l)) (min (Real.sin (θ-(q-p))) (Real.cos l))

/-- A point of the clean arc field has uniform inward projections on both
families of leg directions and on the isolated corner leg direction. -/
theorem outer_direction_projections {ι : Type*} [Fintype ι] {l p q θ : ℝ}
    (h : OuterAngles l p q θ) (t early late : ι → ℝ)
    (ht : ∀ i, t i ∈ Icc l q) (he : ∀ i, 0 ≤ early i) (hf : ∀ i, 0 ≤ late i) {v : ℂ}
    (hleft : v = tangent l-∑ i, early i • cis (t i))
    (hright : v = tangent q+∑ i, late i • cis (t i)) {α : ℝ} (ha : α ∈ Icc p q) :
    dot v (cis (α+θ-Real.pi/2)) ≤ -inwardSlope l p q θ ∧
      dot v (-cis (α+θ)) ≤ -inwardSlope l p q θ ∧
      dot v (cis (-(Real.pi/2))) ≤ -inwardSlope l p q θ := by
  have hcos : Real.cos (θ+q-l) ≤ Real.cos (α+θ-l) :=
    Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith only [ha.1,h.entry,h.theta]) (by linarith only [h.total_width,Real.pi_pos])
      (by linarith only [ha.2])
  have hsin : Real.sin (θ-(q-p)) ≤ Real.sin (α+θ-q) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [h.actual_width,Real.pi_pos])
      (by linarith only [ha.2,h.total_width,h.entry,h.ordered]) (by linarith only [ha.1])
  have sum_nonneg (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (β : ℝ)
      (hβ : ∀ i, t i-β ∈ Icc (-(Real.pi/2)) (Real.pi/2)) :
      0 ≤ dot (∑ i, m i • cis (t i)) (cis β) := by
    rw [dot_comm,dot_sum_right]
    apply Finset.sum_nonneg
    intro i _
    rw [dot_smul,dot_comm,dot_cis_cis]
    exact mul_nonneg (hm i) (Real.cos_nonneg_of_mem_Icc (hβ i))
  have hX := sum_nonneg early he (α+θ-Real.pi/2) (fun i =>
    ⟨by linarith only [(ht i).1,ha.2,h.total_width,Real.pi_pos],
      by linarith only [(ht i).2,ha.1,h.actual_width]⟩)
  have hY := sum_nonneg late hf (α+θ) (fun i =>
    ⟨by linarith only [(ht i).1,ha.2,h.total_width],
      by linarith only [(ht i).2,ha.1,h.actual_width,Real.pi_pos]⟩)
  have hC := sum_nonneg early he (-(Real.pi/2)) (fun i =>
    ⟨by linarith only [(ht i).1,h.start,Real.pi_pos],by linarith only [(ht i).2,h.stop]⟩)
  refine ⟨?_,?_,?_⟩
  · rw [hleft,sub_dot,dot_tangent_cis,
      show α+θ-Real.pi/2-l = (α+θ-l)-Real.pi/2 by ring,Real.sin_sub_pi_div_two]
    have hm := min_le_left (Real.cos (θ+q-l)) (min (Real.sin (θ-(q-p))) (Real.cos l))
    unfold inwardSlope
    linarith only [hX,hcos,hm]
  · rw [hright,dot_neg,add_dot,dot_tangent_cis]
    have hm : inwardSlope l p q θ ≤ Real.sin (θ-(q-p)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hY,hsin,hm]
  · rw [hleft,sub_dot,dot_tangent_cis,
      show -(Real.pi/2)-l = -l-Real.pi/2 by ring,Real.sin_sub_pi_div_two,Real.cos_neg]
    have hm : inwardSlope l p q θ ≤ Real.cos l := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hC,hm]

/-- The two families of leg forces and the corner leg can be added with
one common mass bound once the clean tangent field is known. -/
theorem outer_leg_loads {ι κ : Type*} [Fintype ι] [Fintype κ] {l p q θ : ℝ}
    (h : OuterAngles l p q θ) (t early late : ι → ℝ)
    (ht : ∀ i, t i ∈ Icc l q) (he : ∀ i, 0 ≤ early i) (hf : ∀ i, 0 ≤ late i) {v : ℂ}
    (hleft : v = tangent l-∑ i, early i • cis (t i))
    (hright : v = tangent q+∑ i, late i • cis (t i)) (u mx my : κ → ℝ)
    (hu : ∀ i, u i ∈ Icc p q) (hx : ∀ i, 0 ≤ mx i) (hy : ∀ i, 0 ≤ my i) {a : ℝ}
    (ha : 0 ≤ a) :
    let E := (∑ i, (mx i • cis (u i+θ-Real.pi/2) + my i • (-cis (u i+θ)))) +
      a • cis (-(Real.pi/2))
    let mass := (∑ i, (mx i+my i)) + a
    ‖E‖ ≤ mass ∧ dot v E ≤ -inwardSlope l p q θ*mass := by
  dsimp only
  constructor
  · apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,norm_neg,norm_cis,norm_cis,Real.norm_of_nonneg (hx i),
        Real.norm_of_nonneg (hy i),mul_one,mul_one]
    · rw [norm_smul,norm_cis,mul_one,Real.norm_of_nonneg ha]
  · rw [dot_add,dot_sum_right,dot_smul,mul_add,mul_comm (-inwardSlope l p q θ) a]
    apply add_le_add
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hp,hq,_⟩ := outer_direction_projections h t early late ht he hf hleft hright (hu i)
      rw [dot_add,dot_smul,dot_smul,mul_add]
      exact add_le_add ((mul_le_mul_of_nonneg_left hp (hx i)).trans_eq (mul_comm _ _))
        ((mul_le_mul_of_nonneg_left hq (hy i)).trans_eq (mul_comm _ _))
    · exact mul_le_mul_of_nonneg_left
        (outer_direction_projections h t early late ht he hf hleft hright ⟨le_rfl,h.ordered⟩).2.2 ha


/-- The two actual clean windows share this estimate. Late E components
occur only in the first window, and take their mass from the same budget. -/
theorem clean_outer_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ] {l p q θ τ width : ℝ}
    (h : OuterAngles l p q θ) (hentry : -θ ≤ p) (t early late : ι → ℝ)
    (ht : ∀ i, t i ∈ Icc l q) (he : ∀ i, 0 ≤ early i) (hf : ∀ i, 0 ≤ late i) {v : ℂ}
    (hleft : v = tangent l-∑ i, early i • cis (t i))
    (hright : v = tangent q+∑ i, late i • cis (t i)) (hv : ‖v‖ ≤ 1)
    (u mx my moved : κ → ℝ) (hu : ∀ i, u i ∈ Icc p q)
    (hx : ∀ i, 0 ≤ mx i) (hy : ∀ i, 0 ≤ my i) (hm : ∀ i, 0 ≤ moved i)
    {a : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hmsum : ∑ i, moved i ≤ τ)
    (hsize : (∑ i, (mx i+my i)) + a ≤ width-τ)
    (hwidth : width ≤ 2*inwardSlope l p q θ)
    (hχ : τ*Real.sin ((q+θ)/2) ≤ Real.cos ((q+θ)/2-l))
    (hsmall : 4*Real.sin ((q+θ)/2) ≤ 1) :
    ‖v + (∑ i, moved i • (1-cis (u i+θ))) +
      ((∑ i, (mx i • cis (u i+θ-Real.pi/2) + my i • (-cis (u i+θ)))) +
        a • cis (-(Real.pi/2)))‖ ≤ 1 := by
  let D := ∑ i, moved i • (1-cis (u i+θ))
  let amp := ∑ i, moved i * Real.sin ((u i+θ)/2)
  let U := q+θ
  let χ := Real.cos (U/2-l)
  have huw : ∀ i, u i+θ ∈ Icc 0 U := fun i =>
    ⟨by linarith only [(hu i).1,hentry],by dsimp only [U]; linarith only [(hu i).2]⟩
  have hl : l ≤ 0 := h.entry.trans (h.ordered.trans h.stop)
  have hUp : U ≤ Real.pi/2 := by dsimp only [U]; linarith only [h.total_width,hl]
  have hU : 0 ≤ U := by dsimp [U]; linarith only [hentry,h.ordered]
  have hπ : U-l ≤ Real.pi := by dsimp [U]; linarith only [h.total_width,Real.pi_pos]
  have hUs : 0 ≤ Real.sin (U/2) := Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hU (by norm_num))
    (by linarith only [hUp,Real.pi_pos])
  have hamp : amp ≤ τ*Real.sin (U/2) := by
    calc
      _ ≤ ∑ i, moved i*Real.sin (U/2) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hm i)
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith only [(huw i).1,Real.pi_pos])
          (by linarith only [hUp,Real.pi_pos])
          (div_le_div_of_nonneg_right (huw i).2 (by norm_num))
      _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hmsum hUs
  have hD : ‖D‖ ≤ 2*amp := by
    unfold D amp
    rw [Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_of_nonneg (hm i),S28.norm_late_E_correction
      ⟨(huw i).1,(huw i).2.trans (hUp.trans (by linarith only [Real.pi_pos]))⟩]
    exact le_of_eq (by ring)
  have hproj : dot v D ≤ -2*χ*amp := by
    unfold D amp
    rw [dot_sum_right,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [dot_smul]
    have hh := S28.late_E_projection (show l ≤ 0 from h.entry.trans (h.ordered.trans h.stop))
      h.stop (huw i) hπ t early ht he
    rw [←hleft] at hh
    change dot v (1-cis (u i+θ)) ≤ -2*Real.sin ((u i+θ)/2)*χ at hh
    exact (mul_le_mul_of_nonneg_left hh (hm i)).trans_eq (by ring)
  obtain ⟨hE,hEp⟩ := outer_leg_loads h t early late ht he hf hleft hright u mx my hu hx hy ha
  exact S28.transferred_initial_norm_le hv hD hproj hE hEp hτ hamp hχ hsmall hwidth hsize

end Bellman.SO2.S27
