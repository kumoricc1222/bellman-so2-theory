import Bellman.SO2.S27.GateBounds

namespace Bellman.SO2.S27
open Set ScalarRoot

private noncomputable def cleared (z u : ℝ) : ℝ :=
  2*b z*(a z-b z*(3-4*z)*u)*v u +
    (-4*a z*z+2*(a z)^2)*(d z u*v u) + ((2*a z-1)*b z*u-a z)*d z u

private theorem cleared_eq {z u : ℝ} (hz : z ∈ Icc (1/4 : ℝ) S28.e27)
    (hu : u ∈ domain z) : cleared z u = d z u * v u * residual z u := by
  have hupper : upper^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hu0 : 0 ≤ u := (Real.sqrt_nonneg _).trans hu.1
  have hu2 : u^2 ≤ 1/2 := hupper ▸ (sq_le_sq₀ hu0 (Real.sqrt_nonneg _)).mpr hu.2
  have hz0 : 0 ≤ z := by linarith only [hz.1]
  have hz1 : z ≤ 8/25 := by linarith only [hz.2,S28.e27_mem_Ioo.2]
  have hd : d z u ≠ 0 := (Real.sqrt_pos.mpr (by
    have hh := mul_le_mul_of_nonneg_left hu2 hz0
    nlinarith only [hh,hz1])).ne'
  have hv : v u ≠ 0 := (Real.sqrt_pos.mpr (by linarith only [hu2])).ne'
  unfold cleared residual
  field_simp
  ring

private noncomputable def rootGraph : Set (ℝ × ℝ) :=
  (Icc (1/4 : ℝ) S28.e27 ×ˢ Icc 0 upper) ∩
    ({w | b w.1 ≤ w.2} ∩ {w | cleared w.1 w.2 = 0})

private theorem rootGraph_compact : IsCompact rootGraph := by
  apply (isCompact_Icc.prod isCompact_Icc).inter_right
  apply IsClosed.inter (isClosed_le _ continuous_snd) (isClosed_eq _ continuous_const)
  · unfold b; fun_prop
  · unfold cleared a b d v; fun_prop

private theorem mem_rootGraph {z u : ℝ} : (z,u) ∈ rootGraph ↔
    z ∈ Icc (1/4 : ℝ) S28.e27 ∧ u ∈ domain z ∧ residual z u = 0 := by
  have hprod (hz : z ∈ Icc (1/4 : ℝ) S28.e27) (hu : u ∈ domain z) :
      0 < d z u*v u := by
    have hupper : upper^2 = 1/2 := Real.sq_sqrt (by norm_num)
    have hu0 : 0 ≤ u := (Real.sqrt_nonneg _).trans hu.1
    have hu2 : u^2 ≤ 1/2 := hupper ▸ (sq_le_sq₀ hu0 (Real.sqrt_nonneg _)).mpr hu.2
    have hh := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ z by linarith only [hz.1])
    exact mul_pos (Real.sqrt_pos.mpr (by nlinarith only [hh,hz.2,S28.e27_mem_Ioo.2]))
      (Real.sqrt_pos.mpr (by linarith only [hu2]))
  constructor
  · rintro ⟨⟨hz,hu⟩,hlo,hzero⟩
    have hu' : u ∈ domain z := ⟨hlo,hu.2⟩
    change cleared z u = 0 at hzero
    rw [cleared_eq hz hu'] at hzero
    exact ⟨hz,hu',(mul_eq_zero.mp hzero).resolve_left (hprod hz hu').ne'⟩
  · rintro ⟨hz,hu,hzero⟩
    refine ⟨⟨hz,⟨(Real.sqrt_nonneg _).trans hu.1,hu.2⟩⟩,hu.1,?_⟩
    change cleared z u = 0
    rw [cleared_eq hz hu,hzero,mul_zero]

@[fun_prop] theorem continuous_branchU : Continuous branchU := by
  letI : CompactSpace rootGraph := isCompact_iff_compactSpace.1 rootGraph_compact
  let project (w : rootGraph) : Icc (1/4 : ℝ) S28.e27 := ⟨w.val.1,(mem_rootGraph.mp w.2).1⟩
  let lift (z : Icc (1/4 : ℝ) S28.e27) : rootGraph :=
    ⟨(z,branchU z),mem_rootGraph.mpr ⟨z.2,branchU_spec z⟩⟩
  have hp : Continuous project := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hleft : Function.LeftInverse lift project := by
    intro w
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have h := mem_rootGraph.mp w.2
    have h₁ := branchU_spec (project w)
    have hz : w.val.1 ≤ 8/25 := by linarith only [h.1.2,S28.e27_mem_Ioo.2]
    exact (residual_strictAntiOn h.1.1 hz).injOn h₁.1 h.2.1 (h₁.2.trans h.2.2.symm)
  have hright : Function.RightInverse lift project := fun _ => rfl
  have hh := isHomeomorph_iff_continuous_bijective.2 ⟨hp,hleft.injective,hright.surjective⟩
  obtain ⟨f,hf,_,hcont⟩ := (isHomeomorph_iff_exists_inverse.mp hh).2
  have he : f = lift := funext fun z => by simpa only [hright z] using hf (lift z)
  rw [he] at hcont
  exact continuous_snd.comp (continuous_subtype_val.comp hcont)

@[fun_prop] theorem continuous_branchAngles : Continuous branchAngles := by
  have h := continuous_branchU
  unfold branchAngles qCoord a d
  fun_prop

theorem continuous_radius_mass : Continuous (fun z : Icc (1/4 : ℝ) S28.e27 =>
    legA z*legB z*candidateMass z) := by
  have h := continuous_branchAngles
  have hA : ∀ z : Icc (1/4 : ℝ) S28.e27, legA z ≠ 0 :=
    fun z => (legA_pos (by linarith only [z.2.2,S28.e27_mem_Ioo.2])).ne'
  unfold candidateMass entryAngle delta
  apply Continuous.mul
  · unfold legA legB; fun_prop
  · apply Continuous.add (Continuous.add (Continuous.div _ _ hA) _) _
    all_goals simp only [legA,legB,branchAngles,qCoord,a,d] <;> fun_prop

end Bellman.SO2.S27
