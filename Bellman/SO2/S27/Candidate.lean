import Bellman.SO2.S27.Branch
import Bellman.SO2.S28.Geometry

/-! The seven straight segments and two arcs in the S27 atlas. -/
namespace Bellman.SO2.S27

open Set
open scoped ENNReal

noncomputable def delta (z l : ℝ) : ℝ := -Real.arcsin (legB z)-l
noncomputable def entryAngle (z l : ℝ) : ℝ := -2*Real.arcsin (legB z)-l

noncomputable def vertexOffset (z l : ℝ) : ℝ :=
  S28.radius z*Real.sin (delta z l)/(1+Real.cos (delta z l))

noncomputable def firstVertex (z l q : ℝ) : ℂ :=
  let θ := Real.arcsin (legB z)
  S28.arcPoint z q (-θ) + vertexOffset z l • tangent (-θ)

private theorem slot_trig {z l : ℝ} (hd : 1 + Real.cos (delta z l) ≠ 0) :
    vertexOffset z l * (1+Real.cos (delta z l)) = S28.radius z*Real.sin (delta z l) ∧
    vertexOffset z l * Real.sin (delta z l) = S28.radius z*(1-Real.cos (delta z l)) := by
  constructor
  · exact div_mul_cancel₀ _ hd
  · unfold vertexOffset
    field_simp [hd]
    linear_combination S28.radius z * Real.sin_sq_add_cos_sq (delta z l)

theorem entry_edge_tangent (z l q : ℝ) (hd : 1+Real.cos (delta z l) ≠ 0) :
    S28.arcPoint z q (entryAngle z l)-firstVertex z l q =
      vertexOffset z l • tangent (entryAngle z l) := by
  let γ := -Real.arcsin (legB z)
  let δ := delta z l
  let e := vertexOffset z l
  let R := S28.radius z
  have hθ : entryAngle z l = γ+δ := by unfold entryAngle δ delta γ; ring
  have hs := slot_trig hd
  change S28.arcPoint z q (entryAngle z l) -
    (S28.arcPoint z q γ+e • tangent γ) = e • tangent (entryAngle z l)
  have ha : (R:ℂ)*(cis δ-1) = (e:ℂ)*Complex.I*(1+cis δ) := by
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.one_re,Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_im,Complex.I_re,Complex.I_im,cis_re,cis_im,
        Complex.add_re,Complex.add_im,zero_mul,mul_zero,zero_sub,sub_zero,add_zero,zero_add,mul_one]
      change R*(Real.cos δ-1) = -(e*Real.sin δ)
      linear_combination hs.2
    · simp only [Complex.mul_re,Complex.mul_im,Complex.sub_im,Complex.one_re,Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_im,Complex.I_re,Complex.I_im,cis_re,cis_im,
        Complex.add_re,Complex.add_im,zero_mul,mul_zero,zero_sub,sub_zero,add_zero,zero_add,mul_one]
      linear_combination -hs.1
  rw [hθ]
  unfold S28.arcPoint arcAt tangent
  simp only [cis_add,Complex.real_smul]
  linear_combination cis γ*ha

private theorem dot_firstVertex_normal (z l q : ℝ) (hd : 1+Real.cos (delta z l) ≠ 0) :
    dot (firstVertex z l q) (cis l) = S28.s27BalanceEquation z l q := by
  let γ := -Real.arcsin (legB z)
  let δ := delta z l
  let e := vertexOffset z l
  let R := S28.radius z
  have hc : Real.cos γ*Real.cos l + Real.sin γ*Real.sin l = Real.cos δ := by
    rw [← Real.cos_sub]; rfl
  have hs : -Real.sin γ*Real.cos l + Real.cos γ*Real.sin l = -Real.sin δ := by
    rw [show -Real.sin γ*Real.cos l+Real.cos γ*Real.sin l =
      -(Real.sin γ*Real.cos l-Real.cos γ*Real.sin l) by ring,← Real.sin_sub]; rfl
  change dot (S28.arcPoint z q γ+e • tangent γ) (cis l) =
    legB z*S28.xForAngle z q*Real.cos l+z*Real.sin l+R*(2*Real.cos δ-1)
  unfold dot S28.arcPoint arcAt
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,cis_re,cis_im,S28.arcCenter,Complex.smul_re,Complex.smul_im,
    tangent_re,tangent_im,smul_eq_mul,zero_mul,add_zero,sub_zero]
  linear_combination R*hc+e*hs-(slot_trig hd).2

theorem firstVertex_tangent {z l q : ℝ} (hd : 1+Real.cos (delta z l) ≠ 0)
    (hb : S28.s27BalanceEquation z l q = 0) :
    firstVertex z l q = dot (firstVertex z l q) (tangent l) • tangent l := by
  have hn := (dot_firstVertex_normal z l q hd).trans hb
  let V := firstVertex z l q
  change dot V (cis l) = 0 at hn
  simp only [dot,cis_re,cis_im] at hn
  have hu := Real.sin_sq_add_cos_sq l
  change V = dot V (tangent l) • tangent l
  apply Complex.ext <;> simp only [dot,Complex.smul_re,Complex.smul_im,smul_eq_mul,tangent_re,tangent_im]
  · linear_combination Real.cos l*hn-V.re*hu
  · linear_combination Real.sin l*hn-V.im*hu

noncomputable def returnArc (z p q : ℝ) :
    Path (S28.endPoint z q-S28.arcPoint z q q) (S28.endPoint z q-S28.arcPoint z q p) :=
  (arcPath (S28.endPoint z q-S28.arcCenter z q) (-(S28.radius z : ℂ)) p q).symm.cast
    (by unfold S28.arcPoint arcAt; ring) (by unfold S28.arcPoint arcAt; ring)

theorem return_arc_mem (z l q t : ℝ) (ht : t ∈ Icc (entryAngle z l) q) :
    S28.endPoint z q - S28.arcPoint z q t ∈ range (returnArc z (entryAngle z l) q) := by
  rw [returnArc,Path.cast_coe,Path.symm_range]
  rw [show S28.endPoint z q-S28.arcPoint z q t =
      arcAt (S28.endPoint z q-S28.arcCenter z q) (-(S28.radius z : ℂ)) t by
        unfold S28.arcPoint arcAt; ring]
  exact S28.arc_mem_path ht

noncomputable def sevenLinePath (z l q : ℝ) : Path 0 (S28.endPoint z q) :=
  let p := entryAngle z l
  let T := firstVertex z l q
  let D := S28.endPoint z q
  let O := S28.arcCenter z q
  let right := S28.firstCorner z q
  let left := S28.oppositeCorner z q
  let A := S28.arcPoint z q p
  let B := S28.arcPoint z q q
  let lead := (segmentPath 0 T).trans ((segmentPath T A).trans
    ((arcPath O (S28.radius z) p q).trans (segmentPath B right)))
  let tail := (segmentPath left (D-B)).trans ((returnArc z p q).trans
    ((segmentPath (D-A) (D-T)).trans (segmentPath (D-T) D)))
  lead.trans ((segmentPath right left).trans tail)

noncomputable def candidate (z : Icc (1/4 : ℝ) S28.e27) : Curve :=
  (sevenLinePath z (branchAngles z).1 (branchAngles z).2).toContinuousMap

theorem length_sevenLinePath {z l q : ℝ} (hr : 0 ≤ S28.radius z) (hpq : entryAngle z l ≤ q) :
    length (sevenLinePath z l q).toContinuousMap =
      ENNReal.ofReal (2*‖firstVertex z l q‖ +
        2*‖S28.arcPoint z q (entryAngle z l)-firstVertex z l q‖ +
        2*S28.radius z*(q-entryAngle z l) +
        2*‖S28.firstCorner z q-S28.arcPoint z q q‖ +
        ‖S28.oppositeCorner z q-S28.firstCorner z q‖) := by
  let p := entryAngle z l
  let V := firstVertex z l q
  let D := S28.endPoint z q
  let A := S28.arcPoint z q p
  let B := S28.arcPoint z q q
  let U := S28.firstCorner z q
  let W := S28.oppositeCorner z q
  let m := S28.radius z*(q-p)
  have hArc0 : length (arcPath (S28.arcCenter z q) (S28.radius z) p q).toContinuousMap =
      ENNReal.ofReal m := by
    rw [length_arcPath,Complex.norm_real,Real.norm_of_nonneg hr]
    exact hpq
  have hArc : length (returnArc z p q).toContinuousMap = ENNReal.ofReal m := by
    change length ((arcPath (D-S28.arcCenter z q) (-(S28.radius z : ℂ)) p q).symm).toContinuousMap = _
    rw [length_path_symm,length_arcPath _ _ hpq,norm_neg,Complex.norm_real,Real.norm_of_nonneg hr]
  have hB : D-B-W = U-B := by dsimp [W,S28.oppositeCorner]; abel
  have hV : D-V-(D-A) = A-V := by abel
  have hD : D-(D-V) = V := by abel
  have hM : 0 ≤ m := mul_nonneg hr (sub_nonneg.mpr hpq)
  change length (((segmentPath 0 V).trans ((segmentPath V A).trans
      ((arcPath (S28.arcCenter z q) (S28.radius z) p q).trans (segmentPath B U)))).trans
      ((segmentPath U W).trans ((segmentPath W (D-B)).trans ((returnArc z p q).trans
        ((segmentPath (D-A) (D-V)).trans (segmentPath (D-V) D)))))).toContinuousMap = _
  simp only [length_path_trans,length_segmentPath,sub_zero,hArc0,hArc,hB,hV,hD]
  have hVA := norm_nonneg (A-V)
  have hB0 := norm_nonneg (U-B)
  have hW0 := norm_nonneg (W-U)
  have hV0 := norm_nonneg V
  rw [← ENNReal.ofReal_add hM hB0,
    ← ENNReal.ofReal_add hVA (add_nonneg hM hB0),
    ← ENNReal.ofReal_add hV0 (add_nonneg hVA (add_nonneg hM hB0)),
    ← ENNReal.ofReal_add hVA hV0,
    ← ENNReal.ofReal_add hM (add_nonneg hVA hV0),
    ← ENNReal.ofReal_add hB0 (add_nonneg hM (add_nonneg hVA hV0)),
    ← ENNReal.ofReal_add hW0 (add_nonneg hB0 (add_nonneg hM (add_nonneg hVA hV0)))]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  change ‖V‖+(‖A-V‖+(m+‖U-B‖)) + (‖W-U‖+(‖U-B‖+(m+(‖A-V‖+‖V‖)))) =
    2*‖V‖+2*‖A-V‖+2*S28.radius z*(q-p)+2*‖U-B‖+‖W-U‖
  dsimp only [m]
  ring


private theorem vertex_length_sum (z l q : ℝ) (hd : 1+Real.cos (delta z l) ≠ 0) :
    dot (firstVertex z l q) (tangent l) + vertexOffset z l =
      S28.initialLength z l q + 2*S28.radius z*Real.sin (delta z l) := by
  let γ := -Real.arcsin (legB z)
  let δ := delta z l
  let e := vertexOffset z l
  let R := S28.radius z
  have hc : Real.sin γ*Real.sin l+Real.cos γ*Real.cos l = Real.cos δ := by
    rw [add_comm,←Real.cos_sub]; rfl
  have hs : Real.sin γ*Real.cos l-Real.cos γ*Real.sin l = Real.sin δ := by
    rw [←Real.sin_sub]; rfl
  change dot (S28.arcPoint z q γ+e • tangent γ) (tangent l)+e =
    S28.initialLength z l q+2*R*Real.sin δ
  unfold S28.initialLength dot S28.arcPoint arcAt
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,cis_re,cis_im,Complex.smul_re,Complex.smul_im,
    tangent_re,tangent_im,smul_eq_mul,zero_mul,add_zero,sub_zero,mul_neg,neg_mul]
  linear_combination R*hs+e*hc+(slot_trig hd).1

private theorem geometry_candidate (z : Icc (1/4 : ℝ) S28.e27) :
    0 < (S28.endPoint z (branchAngles z).2).re ∧
      length (candidate z) = ENNReal.ofReal (S28.s27Length z (branchAngles z).1 (branchAngles z).2) := by
  let l := (branchAngles z).1
  let q := (branchAngles z).2
  let θ := Real.arcsin (legB z)
  let δ := delta z l
  let u := branchU z
  let R := S28.radius z
  let e := vertexOffset z l
  let V := firstVertex z l q
  have hz : (z:ℝ) ∈ Ioo 0 1 := ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  obtain ⟨hθ,hθl,hl,hpq,hqn⟩ := branch_angle_constraints z
  change Real.pi/6 ≤ θ at hθ
  change θ ≤ -l at hθl
  change -l ≤ Real.pi/4 at hl
  change entryAngle z l ≤ q at hpq
  change q < 0 at hqn
  have hq : q ∈ Ioo (-(Real.pi/2)) 0 := by
    refine ⟨?_,hqn⟩
    have hp : -(Real.pi/2) < entryAngle z l := by
      change -(Real.pi/2) < -2*θ-l
      linarith only [hθl,hl,Real.pi_pos]
    exact hp.trans_le hpq
  have hδ : δ ∈ Icc 0 (Real.pi/2) := ⟨by change 0 ≤ -θ-l; linarith only [hθl],
    by change -θ-l ≤ Real.pi/2; linarith only [hθ,hl,Real.pi_pos]⟩
  have hcδ : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [hδ.1,Real.pi_pos],hδ.2⟩
  have hsδ : 0 ≤ Real.sin δ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ.1 (by linarith only [hδ.2,Real.pi_pos])
  have hd : 1+Real.cos δ ≠ 0 := by positivity
  have ha : 0 < legA z := legA_pos hz.2
  have hb : 0 < legB z := legB_pos hz.1
  have ha₁ : legA z < 1 := by
    have hs := legA_sq hz.2.le
    nlinarith only [hs,hz.1,ha,sq_nonneg (legA z-1)]
  have hbsq := legB_sq hz.1.le
  have hc_l : 2/3 ≤ Real.cos l := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi
      (show 0 ≤ -l by linarith only [hθ,hθl,Real.pi_pos])
      (show Real.pi/4 ≤ Real.pi by linarith only [Real.pi_pos]) hl
    rw [Real.cos_neg,Real.cos_pi_div_four] at h
    have h0 : (2/3:ℝ) ≤ Real.sqrt 2/2 := by
      apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
      rw [div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    exact h0.trans h
  have hcpos : 0 < Real.cos l := by linarith only [hc_l]
  have hsinl : Real.sin l = -u := (trig_of_branch z).1
  have hu0 : 0 < u := hb.trans_le (branchU_spec z).1.1
  have hu : u ≤ 3/4 := (branchU_spec z).1.2.trans (by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    change (Real.sqrt (1/2))^2 ≤ (3/4)^2
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num)
  have hbHalf : 1/2 ≤ legB z := by
    apply (sq_le_sq₀ (by norm_num) hb.le).mp
    linarith only [hbsq,z.2.1]
  have hR : 0 < R := mul_pos ha hb
  have he : 0 ≤ e := div_nonneg (mul_nonneg hR.le hsδ) (by positivity)
  have hθsin : Real.sin θ = legB z :=
    Real.sin_arcsin (by linarith only [hb]) (by nlinarith only [hbsq,hz.2,hb,sq_nonneg (legB z-1)])
  have hθcos : Real.cos θ = legA z := by
    dsimp [θ]
    rw [Real.cos_arcsin,hbsq]
    rfl
  have hVim : 0 < V.im := by
    have eq : V.im = z*(1-legA z)+e*legA z := by
      dsimp only [V,firstVertex]
      change (S28.arcPoint z q (-θ)+e • tangent (-θ)).im = _
      simp only [S28.arcPoint,arcAt,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,add_zero,S28.arcCenter,cis_im,Complex.smul_im,tangent_im,smul_eq_mul,
        Real.sin_neg,Real.cos_neg,hθsin,hθcos,S28.radius]
      linear_combination -(legA z)*hbsq
    rw [eq]
    exact add_pos_of_pos_of_nonneg (mul_pos hz.1 (sub_pos.mpr ha₁)) (mul_nonneg he ha.le)
  have hB := (branch_solves_contacts z).2
  have hV := firstVertex_tangent hd hB
  have hlenV : 0 ≤ dot V (tangent l) := by
    have heq := congrArg Complex.im hV
    simp only [Complex.smul_im,tangent_im,smul_eq_mul] at heq
    exact (pos_of_mul_pos_left (heq ▸ hVim) hcpos.le).le
  have hGap : 0 < z*u-R*(1-Real.cos l) := by
    have hA : legA z*u ≤ u := mul_le_of_le_one_left hu0.le ha₁.le
    have hBb : (1/2)*(1+Real.cos l) ≤ legB z*(1+Real.cos l) :=
      mul_le_mul_of_nonneg_right hbHalf (by positivity)
    have hh : legA z*u < legB z*(1+Real.cos l) := by linarith only [hA,hu,hc_l,hBb]
    have hi := mul_lt_mul_of_pos_left hh hb
    have huEq := Real.sin_sq_add_cos_sq l
    rw [hsinl,neg_pow_two] at huEq
    have ht : R*u < (z:ℝ)*(1+Real.cos l) := by
      change legA z*legB z*u < _
      nlinarith only [hi,congrArg (fun r : ℝ => r*(1+Real.cos l)) hbsq]
    apply pos_of_mul_pos_left _ (by positivity : (0:ℝ) ≤ 1+Real.cos l)
    nlinarith only [mul_lt_mul_of_pos_right ht hu0,
      congrArg (fun r : ℝ => R*r) huEq]
  have hEnd : 0 < (S28.endPoint z q).re := by
    have heq : (S28.endPoint z q).re*Real.cos l =
        (z:ℝ)*u-R*(1-Real.cos l)+2*R*(1-Real.cos δ) := by
      change legB z*S28.xForAngle z q*Real.cos l+z*Real.sin l+R*(2*Real.cos δ-1) = 0 at hB
      rw [hsinl] at hB
      simp only [S28.endPoint]
      change (legB z*S28.xForAngle z q+R)*Real.cos l = _
      linear_combination hB
    apply pos_of_mul_pos_left _ hcpos.le
    rw [heq]
    exact add_pos_of_pos_of_nonneg hGap (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _)))
  have hqcos := S28.cos_pos_of_sector_angle hq
  have hqsin : Real.sin q < 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hq.2) (by linarith only [hq.1,Real.pi_pos])
    simpa using h
  have hExit : 0 ≤ S28.exitLength z q :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hR.le) (div_nonpos_of_nonpos_of_nonneg hqsin.le (by positivity))
  have hMid : 0 ≤ S28.middleLength z q := (div_pos hEnd (neg_pos.mpr hqsin)).le
  have h1 : ‖V‖ = dot V (tangent l) := by
    calc
      ‖V‖ = ‖dot V (tangent l) • tangent l‖ := congrArg norm hV
      _ = _ := by rw [norm_smul,Real.norm_of_nonneg hlenV,norm_tangent,mul_one]
  have h2 : ‖S28.arcPoint z q (entryAngle z l)-V‖ = e := by
    rw [entry_edge_tangent z l q hd,norm_smul,Real.norm_of_nonneg he,norm_tangent,mul_one]
  refine ⟨hEnd,?_⟩
  change length (sevenLinePath z l q).toContinuousMap = _
  rw [length_sevenLinePath hR.le hpq,h1,h2,S28.exit_tangent hqcos,S28.middle_tangent_of_mem hz hq]
  simp only [norm_smul,Real.norm_of_nonneg hExit,Real.norm_of_nonneg hMid,norm_tangent,mul_one]
  congr 1
  have hs := vertex_length_sum z l q hd
  have hf := S28.straight_sum_of_mem hz hq (branch_solves_contacts z).1
  unfold S28.s27Length
  change 2*dot V (tangent l)+2*e+2*R*(q-entryAngle z l)+2*S28.exitLength z q+S28.middleLength z q =
    R*((2*legB z*Real.cos l-legB z*Real.cos q-3*legA z*Real.sin q)/legA z +
      2*(q-entryAngle z l)+4*Real.sin δ)
  linear_combination 2*hs+hf

theorem endpoint_re_pos (z : Icc (1/4 : ℝ) S28.e27) :
    0 < (S28.endPoint z (branchAngles z).2).re := (geometry_candidate z).1

theorem length_candidate (z : Icc (1/4 : ℝ) S28.e27) :
    length (candidate z) = ENNReal.ofReal (S28.s27Length z (branchAngles z).1 (branchAngles z).2) :=
  (geometry_candidate z).2

theorem candidate_rectifiable (z : Icc (1/4 : ℝ) S28.e27) : Rectifiable (candidate z) := by
  rw [Rectifiable,length_candidate]
  exact ENNReal.ofReal_lt_top.ne

end Bellman.SO2.S27
