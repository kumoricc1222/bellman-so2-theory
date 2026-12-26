import Bellman.SO2.S28.Support

/-! Compatibility of the S28 construction at the two adjacent atlas events. -/

open Set
open scoped ENNReal

namespace Bellman.SO2.S28

theorem candidate_attains_at_right {z : Icc e27 S29.e28} (hz : (z : ℝ) = S29.e28) :
    length (candidate z) = optimum z := by
  let p := (branchAngles z).1
  let q := (branchAngles z).2
  have hEq := (branch_right_event z).2 hz
  have hp : p ∈ Ioo (-(Real.pi/2)) 0 :=
    (sector_angle_mem (e27_e28_subset_parameterBand z.2) (branchAngles_spec z).1).1
  have hf : residual (z : ℝ) (p,p) = 0 := by
    have h : residual (z : ℝ) (p,q) = 0 := (branchAngles_spec z).2
    have he : p = q := hEq
    rwa [← he] at h
  rw [length_candidate]
  change ENNReal.ofReal (atlasLength z p q) = optimum z
  rw [← (show p = q from hEq), hz]
  exact endpoint_formula_eq_optimum hp (hz ▸ hf)

private noncomputable def s27delta (z l : ℝ) : ℝ := -Real.arcsin (legB z) - l

private noncomputable def s27entryAngle (z l : ℝ) : ℝ := -2*Real.arcsin (legB z) - l

/-- The second S27 equation before the added tangent segments shrink to zero. -/
noncomputable def s27BalanceEquation (z l q : ℝ) : ℝ :=
  legB z*xForAngle z q*Real.cos l + z*Real.sin l + radius z*(2*Real.cos (s27delta z l)-1)

/-- The atlas's S27 length formula at its candidate parameters. -/
noncomputable def s27Length (z l q : ℝ) : ℝ :=
  radius z * ((2*legB z*Real.cos l-legB z*Real.cos q-3*legA z*Real.sin q)/legA z
    + 2*(q-s27entryAngle z l) + 4*Real.sin (s27delta z l))

/-- At e27 the root solves both equations of the adjacent branch with zero slot width. -/
theorem left_event_s27_equations {z : Icc e27 S29.e28} (hz : (z : ℝ) = e27) :
    contactEquation z (branchAngles z).1 (branchAngles z).2 = 0 ∧
    s27BalanceEquation z (branchAngles z).1 (branchAngles z).2 = 0 := by
  have hp := (branch_left_event z).2 hz
  have hd : s27delta z (branchAngles z).1 = 0 := by rw [s27delta, hp, sub_self]
  have hf : balanceEquation z (branchAngles z).1 (branchAngles z).2 = 0 :=
    congrArg Prod.snd (branchAngles_spec z).2
  refine ⟨congrArg Prod.fst (branchAngles_spec z).2, ?_⟩
  rw [s27BalanceEquation, hd, Real.cos_zero]
  norm_num [balanceEquation, radius] at hf ⊢
  exact hf

theorem left_event_length_matches_s27 {z : Icc e27 S29.e28} (hz : (z : ℝ) = e27) :
    length (candidate z) = ENNReal.ofReal (s27Length z (branchAngles z).1 (branchAngles z).2) := by
  have hp := (branch_left_event z).2 hz
  have hd : s27delta z (branchAngles z).1 = 0 := by rw [s27delta, hp, sub_self]
  have he : s27entryAngle z (branchAngles z).1 = (branchAngles z).1 := by
    rw [s27entryAngle, hp]
    ring
  rw [length_candidate, s27Length, hd, he, Real.sin_zero]
  simp [atlasLength, radius]

end Bellman.SO2.S28
