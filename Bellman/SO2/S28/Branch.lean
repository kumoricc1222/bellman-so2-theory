import Bellman.SO2.S28.Angles
import Bellman.SO2.S28.SlotEvent
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The connected S28 root

The two scalar interval endpoints encode the two exact events. Strict
monotonicity and the intermediate value theorem replace the local Newton
boxes for existence and uniqueness. A compact graph joins the roots across
the whole closed parameter interval.
-/

open Set

namespace Bellman.SO2.S28

open S29 (D D_pos D_sq Q Q_pos e28 endpointPolynomial e28_spec)

theorem e27_e28_subset_parameterBand : Icc e27 e28 ⊆ parameterBand :=
  Icc_subset_Icc e27_spec.1.1 e28_mem_parameterBand.2

private theorem poly_strictMonoOn_band : StrictMonoOn endpointPolynomial parameterBand := by
  intro x hx y hy hxy
  let u := x - 3/10
  let v := y - 3/10
  have hu : 0 ≤ u := sub_nonneg.2 hx.1
  have hv : 0 ≤ v := sub_nonneg.2 hy.1
  have hm : endpointPolynomial y - endpointPolynomial x =
      (y-x) * (961/25 + (1664/5)*(u+v) + 512*(u^2+u*v+v^2)) := by
    dsimp [u, v, endpointPolynomial]
    ring
  apply sub_pos.mp
  rw [hm]
  have hpos : 0 < y-x := sub_pos.2 hxy
  positivity

private theorem collapsed_q_values {z : ℝ} (hz : z ∈ parameterBand) :
    qCos z (collapsedS z) = 3 * legB z / D z ∧
      qSin z (collapsedS z) = -legA z / D z := by
  have hz₀ : 0 ≤ z := by linarith only [hz.1]
  have hz₁ : z ≤ 1 := by linarith only [hz.2]
  have hd := D_pos hz₀
  have hsq := D_sq hz₀
  have hden : qDen z (collapsedS z) = (1 + 2*z) / D z := by
    unfold qDen
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    have hs : collapsedS z ∈ Icc 0 (legB z) := ⟨(collapsedS_pos hz).le, (collapsedS_lt_legB hz).le⟩
    rw [Real.sq_sqrt (qDen_rad_pos hz hs).le, collapsedS, div_pow, div_pow,
      ← mul_div_assoc, sub_div' (pow_ne_zero _ hd.ne'), legA_sq hz₁, hsq, Q]
    congr 1
    ring
  rw [qCos, qSin, hden, collapsedS]
  constructor
  · field_simp [hd.ne']
    linear_combination 2 * legB z * legA_sq hz₁
  · field_simp [hd.ne']
    ring

private theorem collapsed_balance_scalar {z : ℝ} (hz : z ∈ parameterBand) :
    balanceEquation z (collapsedAngle z) (collapsedAngle z) =
      legB z * pCos (collapsedS z) * scalarResidual z (collapsedS z) := by
  have hz₀ : 0 < z := by linarith only [hz.1]
  have hz₁ : z < 1 := by linarith only [hz.2]
  have hs : collapsedS z ∈ Icc 0 (legB z) := ⟨(collapsedS_pos hz).le, (collapsedS_lt_legB hz).le⟩
  obtain ⟨hcos, hsin⟩ := collapsedAngle_values hz₀ hz₁
  obtain ⟨hqc, hqs⟩ := collapsed_q_values hz
  have hpc : Real.cos (collapsedAngle z) = pCos (collapsedS z) := by
    have hpos : 0 ≤ Real.cos (collapsedAngle z) := by
      rw [hcos]
      have := legB_pos hz₀
      have := D_pos hz₀.le
      positivity
    apply (sq_eq_sq₀ hpos (pCos_pos hz hs).le).mp
    rw [pCos, Real.sq_sqrt (pCos_rad_pos hz hs).le]
    have hss : Real.sin (collapsedAngle z) = -collapsedS z := by rw [hsin, collapsedS, neg_div]
    have hsum := Real.sin_sq_add_cos_sq (collapsedAngle z)
    rw [hss, neg_pow_two] at hsum
    linarith only [hsum]
  exact balance_eq_scalar_mul hz hs (by rw [hsin, collapsedS, neg_div]) hpc
    (hsin.trans hqs.symm) (hcos.trans hqc.symm)

theorem scalar_at_collapse_nonneg_iff {z : ℝ} (hz : z ∈ parameterBand) :
    0 ≤ scalarResidual z (collapsedS z) ↔ z ≤ e28 := by
  have hz₀ : 0 < z := by linarith only [hz.1]
  have hz₁ : z < 1 := by linarith only [hz.2]
  have hs : collapsedS z ∈ Icc 0 (legB z) := ⟨(collapsedS_pos hz).le, (collapsedS_lt_legB hz).le⟩
  have hm := mul_pos (legB_pos hz₀) (pCos_pos hz hs)
  have ha := legA_pos hz₁
  have hb := legB_pos hz₀
  have hd := D_pos hz₀.le
  have hQ := Q_pos hz₀.le
  have hh : 0 < legA z * legB z / ((1 + 2*z) * D z) := by positivity
  calc
    _ ↔ 0 ≤ balanceEquation z (collapsedAngle z) (collapsedAngle z) := by
      rw [collapsed_balance_scalar hz, mul_nonneg_iff_of_pos_left hm]
    _ ↔ legB z * (1+32*z) ≤ Q z * D z := by
      rw [balance_of_collapsedAngle hz₀ hz₁, mul_nonneg_iff_of_pos_left hh, sub_nonneg]
    _ ↔ endpointPolynomial z ≤ 0 := by
      rw [← sq_le_sq₀ (by positivity : 0 ≤ legB z * (1+32*z))
        (by positivity : 0 ≤ Q z * D z), ← sub_nonpos, squared_endpoint_gap hz₀.le]
    _ ↔ z ≤ e28 := by
      rw [← e28_spec.2]
      exact poly_strictMonoOn_band.le_iff_le hz e28_mem_parameterBand

theorem scalar_at_slot_nonpos_iff {z : ℝ} (hz : z ∈ parameterBand) :
    scalarResidual z (legB z) ≤ 0 ↔ e27 ≤ z := by
  rw [scalar_at_slot hz, ← e27_spec.2]
  exact slot_strictAntiOn.le_iff_le hz e27_spec.1

theorem scalar_root_existsUnique {z : ℝ} (hz : z ∈ Icc e27 e28) :
    ∃! s : ℝ, s ∈ Icc (collapsedS z) (legB z) ∧ scalarResidual z s = 0 := by
  have h := e27_e28_subset_parameterBand hz
  have hsub : Icc (collapsedS z) (legB z) ⊆ Icc 0 (legB z) :=
    Icc_subset_Icc (collapsedS_pos h).le le_rfl
  have hlow := (scalar_at_collapse_nonneg_iff h).2 hz.2
  have hhi := (scalar_at_slot_nonpos_iff h).2 hz.1
  obtain ⟨s, hs, hf⟩ := intermediate_value_Icc' (collapsedS_lt_legB h).le
    ((scalar_continuousOn h).mono hsub) (show (0 : ℝ) ∈ Icc _ _ from ⟨hhi, hlow⟩)
  exact ⟨s, ⟨hs, hf⟩, fun t ht => (scalar_strictAntiOn h).injOn (hsub ht.1) (hsub hs)
    (ht.2.trans hf.symm)⟩

theorem sector_root_existsUnique {z : ℝ} (hz : z ∈ Icc e27 e28) :
    ∃! pq : ℝ × ℝ, pq ∈ angleSector z ∧ residual z pq = 0 := by
  obtain ⟨s, hs, huniq⟩ := scalar_root_existsUnique hz
  have hb := e27_e28_subset_parameterBand hz
  refine ⟨(firstAngle s, secondAngle z s),
    ⟨angles_in_sector hb hs.1, angles_residual_eq_zero hb hs.1 hs.2⟩, ?_⟩
  rintro ⟨p,q⟩ h
  obtain ⟨u, hu, hf, he⟩ := angles_of_atlas_root hb h.1 h.2
  rw [huniq u ⟨hu,hf⟩] at he
  exact he

/-- Within the isolating parameter band the sector exists exactly between its two events. -/
theorem sector_root_exists_iff {z : ℝ} (hz : z ∈ parameterBand) :
    (∃ pq ∈ angleSector z, residual z pq = 0) ↔ z ∈ Icc e27 e28 := by
  constructor
  · rintro ⟨⟨p,q⟩, hsector, hf⟩
    obtain ⟨s, hs, hzero, _⟩ := angles_of_atlas_root hz hsector hf
    have hlo : collapsedS z ∈ Icc 0 (legB z) := ⟨(collapsedS_pos hz).le, (collapsedS_lt_legB hz).le⟩
    have hhi : legB z ∈ Icc 0 (legB z) := ⟨Real.sqrt_nonneg _, le_rfl⟩
    have hmem : s ∈ Icc 0 (legB z) := ⟨hlo.1.trans hs.1, hs.2⟩
    have hleft := (scalar_strictAntiOn hz).antitoneOn hmem hhi hs.2
    have hright := (scalar_strictAntiOn hz).antitoneOn hlo hmem hs.1
    rw [hzero] at hleft hright
    exact ⟨(scalar_at_slot_nonpos_iff hz).1 hleft, (scalar_at_collapse_nonneg_iff hz).1 hright⟩
  · intro h
    exact ExistsUnique.exists (sector_root_existsUnique h)

/-- The scalar coordinate of the atlas branch, defined on the verified closed interval. -/
noncomputable def branchS (z : Icc e27 e28) : ℝ :=
  Classical.choose (ExistsUnique.exists (scalar_root_existsUnique z.2))

theorem branchS_spec (z : Icc e27 e28) :
    branchS z ∈ Icc (collapsedS z) (legB z) ∧ scalarResidual z (branchS z) = 0 :=
  Classical.choose_spec (ExistsUnique.exists (scalar_root_existsUnique z.2))

noncomputable def branchAngles (z : Icc e27 e28) : ℝ × ℝ :=
  (firstAngle (branchS z), secondAngle z (branchS z))

theorem branchAngles_spec (z : Icc e27 e28) :
    branchAngles z ∈ angleSector z ∧ residual z (branchAngles z) = 0 := by
  have h := e27_e28_subset_parameterBand z.2
  exact ⟨angles_in_sector h (branchS_spec z).1,
    angles_residual_eq_zero h (branchS_spec z).1 (branchS_spec z).2⟩

theorem branch_left_event (z : Icc e27 e28) :
    (branchAngles z).1 = -Real.arcsin (legB z) ↔ (z : ℝ) = e27 := by
  have hz := e27_e28_subset_parameterBand z.2
  have hs := branchS_spec z
  have hs' : branchS z ∈ Icc 0 (legB z) :=
    ⟨(collapsedS_pos hz).le.trans hs.1.1, hs.1.2⟩
  have h₁ : -1 ≤ -(legB z) := by linarith only [(legs_bounds hz).2.2.2]
  have h₂ : -1 ≤ -branchS z := h₁.trans (neg_le_neg hs'.2)
  have h₃ : -(legB z) ≤ 1 := by linarith only [(legs_bounds hz).2.2.1]
  have h₄ : -branchS z ≤ 1 := by linarith only [hs'.1]
  change firstAngle (branchS z) = -Real.arcsin (legB z) ↔ (z : ℝ) = e27
  rw [firstAngle, ← Real.arcsin_neg]
  constructor
  · intro h
    have h' := neg_injective (Real.strictMonoOn_arcsin.injOn ⟨h₂,h₄⟩ ⟨h₁,h₃⟩ h)
    have hf := hs.2
    rw [h', scalar_at_slot hz] at hf
    exact slot_strictAntiOn.injOn hz e27_spec.1 (hf.trans e27_spec.2.symm)
  · intro he
    have hf : slotResidual z = 0 := by rw [he, e27_spec.2]
    have hsc : scalarResidual z (legB z) = 0 := (scalar_at_slot hz).trans hf
    exact congrArg (fun t : ℝ => Real.arcsin (-t))
      ((scalar_strictAntiOn hz).injOn hs' ⟨Real.sqrt_nonneg _, le_rfl⟩ (hs.2.trans hsc.symm))

theorem branch_right_event (z : Icc e27 e28) :
    (branchAngles z).1 = (branchAngles z).2 ↔ (z : ℝ) = e28 := by
  have hz := e27_e28_subset_parameterBand z.2
  have hz₀ : 0 < (z : ℝ) := by linarith only [hz.1]
  have hz₁ : (z : ℝ) < 1 := by linarith only [hz.2]
  let p := (branchAngles z).1
  let q := (branchAngles z).2
  have hp : p ∈ Ioo (-(Real.pi / 2)) 0 := firstAngle_mem hz (branchS_spec z).1
  have hr : residual z (p,q) = 0 := (branchAngles_spec z).2
  change p = q ↔ (z : ℝ) = e28
  constructor
  · intro h
    rw [← h] at hr
    have hzero := ((collapsed_equations_iff hz₀ hz₁ hp).1 hr).1
    exact poly_strictMonoOn_band.injOn hz e28_mem_parameterBand (hzero.trans e28_spec.2.symm)
  · intro h
    have he : endpointPolynomial (z : ℝ) = 0 := by rw [h, e28_spec.2]
    let u := collapsedAngle z
    have hu := collapsedAngle_mem hz₀ hz₁
    have hcol : residual z (u,u) = 0 := (collapsed_equations_iff hz₀ hz₁ hu).2 ⟨he,rfl⟩
    have hus : (u,u) ∈ angleSector z := by
      have hs := collapsedS_lt_legB hz
      have hsin : Real.sin u = -collapsedS z := by
        dsimp only [u]
        rw [(collapsedAngle_values hz₀ hz₁).2, collapsedS, neg_div]
      have hπ : (0 : ℝ) < Real.pi/2 := by positivity
      have hua : u = Real.arcsin (-collapsedS z) := by
        rw [← hsin, Real.arcsin_sin hu.1.le (hu.2.le.trans hπ.le)]
      exact ⟨by rw [← Real.arcsin_neg, hua]; exact Real.monotone_arcsin (neg_le_neg hs.le),
        le_rfl, hu.2⟩
    obtain ⟨v, hv, hvf, hev⟩ := angles_of_atlas_root hz hus hcol
    have hv' := (scalar_strictAntiOn hz).injOn
      (show branchS z ∈ Icc 0 (legB z) from
        ⟨(collapsedS_pos hz).le.trans (branchS_spec z).1.1, (branchS_spec z).1.2⟩)
      (show v ∈ Icc 0 (legB z) from ⟨(collapsedS_pos hz).le.trans hv.1, hv.2⟩)
      ((branchS_spec z).2.trans hvf.symm)
    have hPair : (p,q) = (u,u) := by
      change branchAngles z = (u,u)
      unfold branchAngles
      rw [hv', ← hev]
    exact (congrArg Prod.fst hPair).trans (congrArg Prod.snd hPair).symm

private noncomputable def clearedResidual (z s : ℝ) : ℝ :=
  2 * legB z * (legA z - legB z * (3 - 4*z) * s) * pCos s
    - 4 * legA z * z * qDen z s * pCos s
    + (legA z - legB z * s) * qDen z s

private theorem cleared_eq_mul {z s : ℝ} (hz : z ∈ parameterBand) (hs : s ∈ Icc 0 (legB z)) :
    clearedResidual z s = qDen z s * pCos s * scalarResidual z s := by
  unfold clearedResidual scalarResidual scalarX
  field_simp [(qDen_pos hz hs).ne', (pCos_pos hz hs).ne']
  ring

private noncomputable def rootGraph : Set (ℝ × ℝ) :=
  (Icc e27 e28 ×ˢ Icc 0 (5/8)) ∩
    ({w | legA w.1 ≤ w.2 * D w.1} ∩
      {w | w.2 ≤ legB w.1} ∩ {w | clearedResidual w.1 w.2 = 0})

private theorem rootGraph_compact : IsCompact rootGraph := by
  unfold rootGraph
  apply (isCompact_Icc.prod isCompact_Icc).inter_right
  refine ((isClosed_le ?_ ?_).inter (isClosed_le continuous_snd ?_)).inter
    (isClosed_eq ?_ continuous_const)
  · unfold legA
    fun_prop
  · unfold D Q
    fun_prop
  · unfold legB
    fun_prop
  · unfold clearedResidual pCos qDen legA legB
    fun_prop

private theorem mem_rootGraph_iff {z s : ℝ} :
    (z,s) ∈ rootGraph ↔ z ∈ Icc e27 e28 ∧
      s ∈ Icc (collapsedS z) (legB z) ∧ scalarResidual z s = 0 := by
  constructor
  · intro h
    obtain ⟨⟨hz, hs⟩, ⟨hl, hu⟩, hf⟩ :
      (z ∈ Icc e27 e28 ∧ s ∈ Icc 0 (5/8)) ∧
        (legA z ≤ s * D z ∧ s ≤ legB z) ∧ clearedResidual z s = 0 := h
    have hb := e27_e28_subset_parameterBand hz
    have hs' : s ∈ Icc 0 (legB z) := ⟨hs.1,hu⟩
    have hd := D_pos (show 0 ≤ z by linarith only [hb.1])
    rw [cleared_eq_mul hb hs'] at hf
    exact ⟨hz, ⟨(div_le_iff₀ hd).2 hl, hu⟩,
      (mul_eq_zero.mp hf).resolve_left (mul_pos (qDen_pos hb hs') (pCos_pos hb hs')).ne'⟩
  · rintro ⟨hz, hs, hf⟩
    have hb := e27_e28_subset_parameterBand hz
    have hp := (collapsedS_pos hb).le.trans hs.1
    have hd := D_pos (show 0 ≤ z by linarith only [hb.1])
    exact ⟨⟨hz, ⟨hp, hs.2.trans (legs_bounds hb).2.2.2⟩⟩,
      ⟨(div_le_iff₀ hd).1 hs.1, hs.2⟩,
      by
        change clearedResidual z s = 0
        rw [cleared_eq_mul hb ⟨hp,hs.2⟩, hf, mul_zero]⟩

/-- The validated scalar root is continuous, including at both event parameters. -/
theorem continuous_branchS : Continuous branchS := by
  letI : CompactSpace rootGraph := isCompact_iff_compactSpace.1 rootGraph_compact
  let project (w : rootGraph) : Icc e27 e28 :=
    ⟨w.val.1, (mem_rootGraph_iff.mp w.2).1⟩
  let lift (z : Icc e27 e28) : rootGraph :=
    ⟨(z, branchS z), mem_rootGraph_iff.mpr ⟨z.2, branchS_spec z⟩⟩
  have hproj : Continuous project :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hleft : Function.LeftInverse lift project := by
    intro w
    apply Subtype.ext
    refine Prod.ext (by rfl) ?_
    have h := (mem_rootGraph_iff.mp w.2)
    have hb := e27_e28_subset_parameterBand h.1
    have hs := branchS_spec (project w)
    exact (scalar_strictAntiOn hb).injOn
      ⟨(collapsedS_pos hb).le.trans hs.1.1, hs.1.2⟩
      ⟨(collapsedS_pos hb).le.trans h.2.1.1, h.2.1.2⟩ (hs.2.trans h.2.2.symm)
  have hright : Function.RightInverse lift project := fun _ => rfl
  have hh := isHomeomorph_iff_continuous_bijective.2 ⟨hproj, hleft.injective, hright.surjective⟩
  obtain ⟨f, hf, _, hcont⟩ := (isHomeomorph_iff_exists_inverse.mp hh).2
  have he : f = lift := funext fun z => by simpa only [hright z] using hf (lift z)
  rw [he] at hcont
  exact continuous_snd.comp (continuous_subtype_val.comp hcont)

theorem continuous_branchAngles : Continuous branchAngles := by
  have h₁ := continuous_branchS
  unfold branchAngles firstAngle secondAngle qSin qDen legA
  fun_prop

end Bellman.SO2.S28
