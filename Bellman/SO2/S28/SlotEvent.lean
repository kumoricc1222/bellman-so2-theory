import Bellman.SO2.S28.Scalar

/-! The event p = -arcsin b is an isolated zero of the one-variable slot residual. -/

open Set

namespace Bellman.SO2.S28

open S29 (e28 e28_spec endpointPolynomial)

noncomputable def slotDen (z : ℝ) : ℝ := Real.sqrt (1 - 4*z^2)

noncomputable def slotNumerator (z : ℝ) : ℝ := legA z - z * (3 - 4*z)

noncomputable def slotResidual (z : ℝ) : ℝ :=
  2 * legB z * slotNumerator z / slotDen z - 4 * legA z * z + 1 - z / legA z

private theorem slotDen_rad_pos {z : ℝ} (hz : z ∈ parameterBand) : 0 < 1 - 4*z^2 := by
  have h₀ : 0 ≤ z := by linarith only [hz.1]
  have h := (sq_le_sq₀ h₀ (by norm_num)).2 hz.2
  linarith only [h]

private theorem slotDen_bounds {z : ℝ} (hz : z ∈ parameterBand) :
    5 / 8 ≤ slotDen z := by
  refine (Real.le_sqrt (by norm_num) (slotDen_rad_pos hz).le).2 ?_
  have h₀ : 0 ≤ z := by linarith only [hz.1]
  have h := (sq_le_sq₀ h₀ (by norm_num)).2 hz.2
  linarith only [h]

theorem scalar_at_slot {z : ℝ} (hz : z ∈ parameterBand) :
    scalarResidual z (legB z) = slotResidual z := by
  have h₀ : 0 ≤ z := by linarith only [hz.1]
  have h₁ : z < 1 := by linarith only [hz.2]
  have ha := (legA_pos h₁).ne'
  have hb := legB_sq h₀
  have hd : qDen z (legB z) = slotDen z := by
    rw [qDen, hb, slotDen]
    ring_nf
  have hp : pCos (legB z) = legA z := by rw [pCos, hb, legA]
  have hn :
      legA z - legB z * (3 - 4*z) * legB z = slotNumerator z := by
    unfold slotNumerator
    linear_combination -(3 - 4*z) * hb
  rw [scalarResidual, scalarX, hd, hn, hp, slotResidual,
    show legB z * legB z = z by simpa only [pow_two] using hb,
    sub_div, div_self ha]
  ring

theorem slot_hasDerivAt_of_rad_pos {z : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1)
    (hzd : 0 < 1 - 4*z^2) :
    HasDerivAt slotResidual
      (slotNumerator z / (legB z * slotDen z)
        + 2 * legB z * (-1 / (2 * legA z) - 3 + 8*z) / slotDen z
        + 8 * legB z * z * slotNumerator z / slotDen z^3
        - 4 * legA z + (2*z-1) / legA z - z / (2 * legA z^3)) z := by
  have ha := legA_pos hz₁
  have hb := legB_pos hz₀
  have hd : 0 < slotDen z := Real.sqrt_pos.2 hzd
  have hv : HasDerivAt (fun x : ℝ => x) 1 z := hasDerivAt_id z
  have hv2 : HasDerivAt (fun x : ℝ => x^2) (2*z) z := by simpa using hv.pow 2
  have ha' : HasDerivAt legA (-1 / (2*legA z)) z := by
    simpa [legA] using (hv.const_sub 1).sqrt (sub_ne_zero.mpr hz₁.ne')
  have hb' : HasDerivAt legB (1 / (2*legB z)) z := by
    simpa [legB] using hv.sqrt hz₀.ne'
  have hd' : HasDerivAt slotDen (- (4*(2*z)) / (2*slotDen z)) z := by
    simpa [slotDen] using ((hv2.const_mul 4).const_sub 1).sqrt hzd.ne'
  have hH : HasDerivAt slotNumerator (-1 / (2*legA z) - 3 + 8*z) z := by
    have h := ha'.sub (hv.mul ((hv.const_mul 4).const_sub 3))
    convert h using 1
    ring
  have hd2 : slotDen z ^ 2 = 1 - 4*z^2 := Real.sq_sqrt hzd.le
  have h := (((((hb'.const_mul 2).mul hH).div hd' hd.ne').sub
    ((ha'.const_mul 4).mul hv)).add_const 1).sub (hv.div ha' ha.ne')
  convert h using 1
  field_simp [ha.ne', hb.ne', hd.ne']
  ring

private def slot_hasDerivAt {z : ℝ} (hz : z ∈ parameterBand) :=
  slot_hasDerivAt_of_rad_pos (show 0 < z by linarith only [hz.1])
    (show z < 1 by linarith only [hz.2]) (slotDen_rad_pos hz)

theorem slot_strictAntiOn : StrictAntiOn slotResidual parameterBand := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro z hz
    exact (slot_hasDerivAt hz).continuousAt.continuousWithinAt
  · intro z hz
    replace hz : z ∈ parameterBand := interior_subset hz
    rw [(slot_hasDerivAt hz).deriv]
    obtain ⟨hal, hau, hbl, hbu⟩ := legs_bounds hz
    have hz₀ : 0 < z := by linarith only [hz.1]
    have ha : 0 < legA z := by linarith only [hal]
    have hb : 0 < legB z := by linarith only [hbl]
    have hdl := slotDen_bounds hz
    have hd : 0 < slotDen z := by linarith only [hdl]
    have hH : slotNumerator z ≤ 3/10 := by
      have h := mul_nonneg (show 0 ≤ z-3/10 by linarith only [hz.1])
        (show 0 ≤ 9/5-4*z by linarith only [hz.2])
      unfold slotNumerator
      nlinarith only [h, hau]
    have h₁ : slotNumerator z / (legB z * slotDen z) ≤ 9/10 := by
      apply (div_le_iff₀ (mul_pos hb hd)).2
      have hm := mul_le_mul hbl hdl (show 0 ≤ (5 / 8 : ℝ) by norm_num) hb.le
      linarith only [hH, hm]
    have h₂ : 2 * legB z * (-1 / (2 * legA z) - 3 + 8*z) / slotDen z ≤ 0 := by
      have hi : (-1 : ℝ) / (2 * legA z) ≤ -1/2 := by
        apply (div_le_iff₀ (by positivity : 0 < 2 * legA z)).2
        linarith only [hau]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hi, hz.2])) hd.le
    have h₃ : 8 * legB z * z * slotNumerator z / slotDen z ^ 3 ≤ 12/5 := by
      apply (div_le_iff₀ (by positivity : 0 < slotDen z ^ 3)).2
      have h₃₁ : 8 * legB z * z ≤ (8 * (5/8) * (39/100) : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbu (by norm_num)) hz.2 hz₀.le (by norm_num)
      have h₃₂ : 8 * legB z * z * slotNumerator z ≤
          (8 * (5/8) * (39/100) * (3/10) : ℝ) :=
        (mul_le_mul_of_nonneg_left hH (by positivity)).trans
          (mul_le_mul_of_nonneg_right h₃₁ (by norm_num))
      have h₃₃ : (5/8 : ℝ)^3 ≤ slotDen z^3 := by gcongr
      linarith only [h₃₂, h₃₃]
    have h₄ : (2*z-1) / legA z ≤ -1/4 := by
      apply (div_le_iff₀ ha).2
      linarith only [hz.2, hau]
    have h₅ : 0 ≤ z / (2 * legA z^3) := by positivity
    linarith only [h₁, h₂, h₃, h₄, h₅, hal]

private theorem slot_positive_at_lower : 0 < slotResidual (3103 / 10000) := by
  let z := (3103 / 10000 : ℝ)
  have ha₀ : (83048 / 100000 : ℝ) ≤ legA z := by
    apply Real.le_sqrt_of_sq_le
    norm_num [z]
  have ha₁ : legA z ≤ 83049 / 100000 := by
    apply Real.sqrt_le_iff.mpr
    norm_num [z]
  have hb₀ : (55704 / 100000 : ℝ) ≤ legB z := by
    apply Real.le_sqrt_of_sq_le
    norm_num [z]
  have hd₁ : slotDen z ≤ 78414 / 100000 := by
    apply Real.sqrt_le_iff.mpr
    norm_num [z]
  have hd : 0 < slotDen z := by
    unfold slotDen
    apply Real.sqrt_pos.2
    norm_num [z]
  have hterm :
      (2*(55704/100000)*(83048/100000-z*(3-4*z))/(78414/100000) : ℝ) ≤
        2 * legB z * slotNumerator z / slotDen z := by
    apply (le_div_iff₀ hd).2
    have hh : (83048/100000-z*(3-4*z) : ℝ) ≤ slotNumerator z :=
      sub_le_sub_right ha₀ _
    have hh' : (0 : ℝ) ≤ 83048/100000-z*(3-4*z) := by norm_num [z]
    have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hb₀ (by norm_num : (0 : ℝ) ≤ 2)) hh hh'
      (by have : 0 ≤ legB z := Real.sqrt_nonneg _; positivity)
    have h₂ := mul_le_mul_of_nonneg_left hd₁ (show
      0 ≤ (2*(55704/100000)*(83048/100000-z*(3-4*z))/(78414/100000) : ℝ) by norm_num [z])
    norm_num [z] at h₁ h₂ ⊢
    linarith only [h₁, h₂]
  have hz_a : z / legA z ≤ z / (83048/100000) := by
    apply div_le_div_of_nonneg_left (by norm_num [z]) (by norm_num) ha₀
  change 0 < slotResidual z
  unfold slotResidual
  norm_num [z] at hterm hz_a ⊢
  linarith only [hterm, hz_a, ha₁]

private theorem slot_negative_at_upper : slotResidual (3104 / 10000) < 0 := by
  let z := (3104 / 10000 : ℝ)
  have ha₀ : (83042 / 100000 : ℝ) ≤ legA z := by
    apply Real.le_sqrt_of_sq_le
    norm_num [z]
  have ha₁ : legA z ≤ 83043 / 100000 := by
    apply Real.sqrt_le_iff.mpr
    norm_num [z]
  have hb₁ : legB z ≤ 55714 / 100000 := by
    apply Real.sqrt_le_iff.mpr
    norm_num [z]
  have hd₀ : (78396 / 100000 : ℝ) ≤ slotDen z := by
    apply Real.le_sqrt_of_sq_le
    norm_num [z]
  have hd : 0 < slotDen z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 78396 / 100000) hd₀
  have hb : 0 ≤ legB z := Real.sqrt_nonneg _
  have hterm : 2 * legB z * slotNumerator z / slotDen z ≤
      (2*(55714/100000)*(83043/100000-z*(3-4*z))/(78396/100000) : ℝ) := by
    apply (div_le_iff₀ hd).2
    have hh : slotNumerator z ≤ (83043/100000-z*(3-4*z) : ℝ) := sub_le_sub_right ha₁ _
    have hh' : (0 : ℝ) ≤ 83043/100000-z*(3-4*z) := by norm_num [z]
    have h₁ := (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb₁ (by norm_num)) hh')
    have h₂ := mul_le_mul_of_nonneg_left hd₀ (show
      0 ≤ (2*(55714/100000)*(83043/100000-z*(3-4*z))/(78396/100000) : ℝ) by norm_num [z])
    norm_num [z] at h₁ h₂ ⊢
    linarith only [h₁, h₂]
  have hz_a : z / (83043/100000) ≤ z / legA z := by
    apply div_le_div_of_nonneg_left (by norm_num [z]) (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 83042 / 100000) ha₀) ha₁
  change slotResidual z < 0
  unfold slotResidual
  norm_num [z] at hterm hz_a ⊢
  linarith only [hterm, hz_a, ha₀]

theorem slot_event_existsUnique :
    ∃! z : ℝ, z ∈ parameterBand ∧ slotResidual z = 0 := by
  have hsub : Icc (3103 / 10000 : ℝ) (3104 / 10000) ⊆ parameterBand :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hc : ContinuousOn slotResidual (Icc (3103 / 10000) (3104 / 10000)) := by
    intro z hz
    exact (slot_hasDerivAt (hsub hz)).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hf⟩ := intermediate_value_Icc' (by norm_num) hc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨slot_negative_at_upper.le, slot_positive_at_lower.le⟩)
  exact ⟨z, ⟨hsub hz, hf⟩, fun w hw => slot_strictAntiOn.injOn hw.1 (hsub hz) (hw.2.trans hf.symm)⟩

/-- The exact S27/S28 transition, initially isolated by its scalar slot equation. -/
noncomputable def e27 : ℝ := Classical.choose (ExistsUnique.exists slot_event_existsUnique)

theorem e27_spec : e27 ∈ parameterBand ∧ slotResidual e27 = 0 :=
  Classical.choose_spec (ExistsUnique.exists slot_event_existsUnique)

theorem e27_mem_Ioo : e27 ∈ Ioo (3103 / 10000) (3104 / 10000) := by
  have h₁ : (3103 / 10000 : ℝ) ∈ parameterBand := by constructor <;> norm_num
  have h₂ : (3104 / 10000 : ℝ) ∈ parameterBand := by constructor <;> norm_num
  refine ⟨?_, ?_⟩
  · exact (slot_strictAntiOn.lt_iff_lt e27_spec.1 h₁).1 (e27_spec.2 ▸ slot_positive_at_lower)
  · exact (slot_strictAntiOn.lt_iff_lt h₂ e27_spec.1).1 (e27_spec.2 ▸ slot_negative_at_upper)

theorem e28_mem_parameterBand : e28 ∈ parameterBand := by
  have hlo := e28_spec.1.1
  have hhi : e28 < 39 / 100 := by
    apply (S29.endpointPolynomial_strictMono.lt_iff_lt hlo (show (39/100 : ℝ) ∈ Ici (3/8) by norm_num)).1
    rw [e28_spec.2]
    norm_num [endpointPolynomial]
  exact ⟨by linarith only [hlo], hhi.le⟩

theorem e27_lt_e28 : e27 < e28 := by linarith only [e27_mem_Ioo.2, e28_spec.1.1]

end Bellman.SO2.S28
