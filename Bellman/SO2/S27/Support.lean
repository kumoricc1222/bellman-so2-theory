import Bellman.SO2.S27.SupportMargins
import Bellman.SO2.S28.Support

/-! Point witnesses for all positively oriented placements. -/
namespace Bellman.SO2.S27
open Set
open scoped ENNReal
open S28 (arcPoint arcCenter endPoint firstCorner oppositeCorner radius xDir yDir theta eta paired witness)

private theorem vertex_witness {z l q t : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (hδ : delta z l ∈ Icc 0 (Real.pi/2)) (ht : t ∈ Icc (-theta z) (entryAngle z l)) :
    radius z ≤ witness z q (Real.pi+t) (endPoint z q) 0 (endPoint z q-firstVertex z l q) := by
  let γ := -theta z
  let δ := delta z l
  let R := radius z
  let e := vertexOffset z l
  have hp : entryAngle z l = γ+δ := by unfold entryAngle γ δ delta theta; ring
  have hh : t-γ ∈ Icc 0 δ := ⟨sub_nonneg.mpr ht.1,by linarith only [ht.2,hp]⟩
  have hc : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [hδ.1,Real.pi_pos],hδ.2⟩
  have he : e*Real.sin δ = R*(1-Real.cos δ) := by
    change (R*Real.sin δ/(1+Real.cos δ))*Real.sin δ = _
    field_simp [show 1+Real.cos δ ≠ 0 by positivity]
    linear_combination R*Real.sin_sq_add_cos_sq δ
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hb := harmonic_lower (A := R) (B := e) (l := 0) (r := δ) hR hh
    (by linarith only [hδ.2,Real.pi_pos]) (by simp)
    (by rw [he]; ring_nf; exact le_rfl)
  have hW : witness z q (Real.pi+t) (endPoint z q) 0 (endPoint z q-firstVertex z l q) =
      R*Real.cos (t-γ)+e*Real.sin (t-γ) := by
    unfold witness
    rw [S28.projection_x_endpoint hz,show cis (Real.pi+t) = -cis t by rw [add_comm,cis_add_pi]]
    simp only [dot_zero,mul_zero,add_zero,sub_sub_cancel_left,dot_neg,neg_dot,neg_neg]
    change -dot (cis t) (arcCenter z q)+dot (cis t) (arcPoint z q γ+e • tangent γ) = _
    rw [dot_add,dot_smul,Real.cos_sub,Real.sin_sub]
    change -dot (cis t) (arcCenter z q)+(dot (cis t) (arcCenter z q+R • cis γ)+
      e*dot (cis t) (tangent γ)) = _
    rw [dot_add,dot_smul]
    simp only [dot_cis,cis_re,cis_im,tangent_re,tangent_im]
    ring
  rw [hW]
  exact hb

private theorem corners_witnesses {z l q : ℝ} (hz : z ∈ Ioo (0:ℝ) 1)
    (hX : 0 ≤ (endPoint z q).re) (hB : legB z ≤ (endPoint z q).im)
    (hR : radius z ≤ (endPoint z q).im)
    (hD : radius z ≤ z+(legA z)^2*(oppositeCorner z q).im-(firstVertex z l q).im) :
    let D := endPoint z q
    let U := oppositeCorner z q
    radius z ≤ witness z q (eta z) 0 D D ∧
    radius z ≤ witness z q (eta z) D D D ∧
    radius z ≤ witness z q (Real.pi/2) D D D ∧
    radius z ≤ witness z q (Real.pi/2) D U (D-firstVertex z l q) := by
  let D := endPoint z q
  let U := oppositeCorner z q
  let A := legA z
  let B := legB z
  let V := firstVertex z l q
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have hy : yDir z (eta z) = Complex.I := by
    unfold yDir eta
    rw [sub_add_cancel]
    apply Complex.ext <;> simp
  have hEta : witness z q (eta z) 0 D D = A*D.im := by
    unfold witness
    rw [hy]
    simp [D,A,dot]
  have hPi : witness z q (Real.pi/2) D D D = D.im := by
    rw [S28.witness_all_endpoint hz,dot_cis,Real.cos_pi_div_two,Real.sin_pi_div_two]
    ring
  have hPi' : witness z q (Real.pi/2) D U (D-V) = z+A^2*U.im-V.im := by
    unfold witness
    rw [S28.projection_x_endpoint hz, dot_cis,Real.cos_pi_div_two,Real.sin_pi_div_two]
    have hu : U.re = 0 := by simp [U,oppositeCorner,firstCorner]
    simp only [arcCenter,D,sub_sub_cancel_left,dot_neg,yDir,dot_cis,Real.sin_add,Real.cos_add,
      Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,zero_add,one_mul,hu,mul_zero,add_zero,
      S28.theta_cos hz,Real.sin_zero,Real.cos_zero]
    ring
  change radius z ≤ witness z q (eta z) 0 D D ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [hEta]
    exact mul_le_mul_of_nonneg_left hB ha
  · rw [S28.witness_all_endpoint hz,dot_cis]
    simp only [eta,Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub,S28.theta_sin hz,S28.theta_cos hz]
    change A*B ≤ D.re*B + D.im*A
    nlinarith only [mul_le_mul_of_nonneg_left hB ha,mul_nonneg (a := D.re) hX hb]
  · rwa [hPi]
  · exact hPi' ▸ hD

private theorem pair_zero (z l q : ℝ) :
    paired (K := range (sevenLinePath z l q)) (endPoint z q) 0 :=
  ⟨⟨0,Path.source _⟩,by rw [sub_zero]; exact ⟨1,Path.target _⟩⟩

private theorem pair_corner (z l q : ℝ) :
    paired (K := range (sevenLinePath z l q)) (endPoint z q) (oppositeCorner z q) := by
  constructor
  · simp only [sevenLinePath,Path.trans_range]
    exact Or.inr (Or.inl ⟨1,Path.target _⟩)
  · rw [oppositeCorner,sub_sub_cancel]
    simp only [sevenLinePath,Path.trans_range]
    exact Or.inl (Or.inr (Or.inr (Or.inr ⟨1,Path.target _⟩)))

private theorem pair_vertex (z l q : ℝ) :
    paired (K := range (sevenLinePath z l q)) (endPoint z q) (firstVertex z l q) := by
  constructor
  · simp only [sevenLinePath,Path.trans_range]
    exact Or.inl (Or.inl ⟨1,Path.target _⟩)
  · simp only [sevenLinePath,Path.trans_range]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0,Path.source _⟩))))

private theorem pair_arc (z l q t : ℝ) (ht : t ∈ Icc (entryAngle z l) q) :
    paired (K := range (sevenLinePath z l q)) (endPoint z q) (arcPoint z q t) := by
  constructor
  · simp only [sevenLinePath,Path.trans_range]
    exact Or.inl (Or.inr (Or.inr (Or.inl (S28.arc_mem_path ht))))
  · simp only [sevenLinePath,Path.trans_range]
    exact Or.inr (Or.inr (Or.inr (Or.inl (return_arc_mem z l q t ht))))

private theorem witnesses_exist (z : Icc (1/4 : ℝ) S28.e27) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    let l := (branchAngles z).1
    let q := (branchAngles z).2
    let K := range (sevenLinePath z l q)
    ∃ X Y H : ℂ, paired (K := K) (endPoint z q) X ∧ paired (K := K) (endPoint z q) Y ∧
      paired (K := K) (endPoint z q) H ∧ radius z ≤ witness z q t X Y H := by
  let l := (branchAngles z).1
  let q := (branchAngles z).2
  let p := entryAngle z l
  let D := endPoint z q
  let C := oppositeCorner z q
  let V := firstVertex z l q
  obtain ⟨hθ,hθl,hl,hpq,hqn⟩ := branch_angle_constraints z
  change Real.pi/6 ≤ theta z at hθ
  change theta z ≤ -l at hθl
  change -l ≤ Real.pi/4 at hl
  change p ≤ q at hpq
  change q < 0 at hqn
  have hz : (z:ℝ) ∈ Ioo 0 1 := ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  have hth := S28.theta_mem hz
  have hη : 0 < eta z ∧ eta z < Real.pi/2 := by
    unfold eta
    exact ⟨sub_pos.mpr hth.2,sub_lt_self _ hth.1⟩
  have hslot : -theta z ≤ p := by change -theta z ≤ -2*theta z-l; linarith only [hθl]
  have hq : q ∈ Ioo (-(Real.pi/2)) 0 :=
    ⟨(neg_lt_neg hth.2).trans_le (hslot.trans hpq),hqn⟩
  have hδ : delta z l ∈ Icc 0 (Real.pi/2) := ⟨by change 0 ≤ -theta z-l; linarith only [hθl],
    by change -theta z-l ≤ Real.pi/2; linarith only [hθ,hl,Real.pi_pos]⟩
  have hM := endpoint_margins z
  obtain ⟨hDb,hDr⟩ := max_le_iff.mp hM.1
  obtain ⟨a,b,c,d⟩ := corners_witnesses hz (endpoint_re_pos z).le hDb hDr hM.2
  have h0 := pair_zero z l q
  have hD : paired (K := range (sevenLinePath z l q)) D D := by
    simpa only [sub_zero] using S28.paired_reflect h0
  have hC := pair_corner z l q
  have hV := S28.paired_reflect (pair_vertex z l q)
  have hI : C.re = 0 := by simp [C,oppositeCorner,firstCorner]
  have hV' : radius z ≤ witness z q (Real.pi-theta z) D C (D-V) := by
    have hw := vertex_witness (q := q) hz hδ (show -theta z ∈ Icc (-theta z) p from ⟨le_rfl,hslot⟩)
    rw [show Real.pi+-theta z = Real.pi-theta z by ring] at hw
    have hCzero : dot (yDir z (Real.pi-theta z)) C = 0 := by
      rw [yDir,sub_add_cancel,cis_pi,dot_neg_one,hI,neg_zero]
    unfold witness at hw ⊢
    simpa only [dot_zero,mul_zero,add_zero,hCzero] using hw
  by_cases h₁ : t ≤ eta z
  · exact ⟨0,D,D,h0,hD,hD,S28.witness_short_arc hz ⟨ht.1,h₁⟩
      (by linarith only [hη.2,Real.pi_pos]) (S28.witness_zero hz q).ge a⟩
  by_cases h₂ : t ≤ Real.pi/2
  · exact ⟨D,D,D,hD,hD,hD,S28.witness_short_arc hz ⟨(not_le.mp h₁).le,h₂⟩
      (by linarith only [hη.1,Real.pi_pos]) b c⟩
  by_cases h₃ : t ≤ Real.pi-theta z
  · exact ⟨D,C,D-V,hD,hC,hV,S28.witness_short_arc hz ⟨(not_le.mp h₂).le,h₃⟩
      (by linarith only [hth.1,Real.pi_pos]) d hV'⟩
  by_cases h₄ : t ≤ Real.pi+p
  · refine ⟨D,0,D-V,hD,h0,hV,?_⟩
    have hh : t-Real.pi ∈ Icc (-theta z) p :=
      ⟨by linarith only [not_le.mp h₃],by linarith only [h₄]⟩
    have hw := vertex_witness (q := q) hz hδ hh
    rwa [show Real.pi+(t-Real.pi) = t by ring] at hw
  by_cases h₅ : t ≤ Real.pi+q
  · have hh : t-Real.pi ∈ Icc p q := ⟨by linarith only [not_le.mp h₄],by linarith only [h₅]⟩
    refine ⟨D,0,D-arcPoint z q (t-Real.pi),hD,h0,S28.paired_reflect (pair_arc z l q _ hh),?_⟩
    have hw := S28.witness_hypotenuse_arc hz q (t-Real.pi)
    rw [show Real.pi+(t-Real.pi) = t by ring] at hw
    exact hw.ge
  · exact ⟨D,0,C,hD,h0,hC,S28.witness_short_arc hz ⟨(not_le.mp h₅).le,ht.2⟩
      (by linarith only [hq.1,Real.pi_pos]) (S28.witness_arc_high hz
        (S28.cos_pos_of_sector_angle hq)).ge (S28.witness_pi hz q).ge⟩

theorem candidate_escapes (z : Icc (1/4 : ℝ) S28.e27) : EscapesAt z (candidate z) := by
  have hz : (z:ℝ) ∈ Ioo 0 1 := ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  rw [escapesAt_iff_supportCost hz.1 hz.2]
  intro n hn
  let P := sevenLinePath z (branchAngles z).1 (branchAngles z).2
  have hK : IsCompact (range P) := isCompact_range P.continuous
  change radius z ≤ supportCost (legA z) (legB z) (range P) n
  obtain ⟨t,ht,he⟩ := Complex.norm_eq_one_iff'.1 hn
  change cis t = n at he
  rcases le_or_gt 0 t with ht₀ | ht₀
  · obtain ⟨X,Y,H,hX,hY,hH,hw⟩ := witnesses_exist z ⟨ht₀,ht.2⟩
    rw [← he]
    exact hw.trans (S28.witness_le_supportCost hz hK hX hY hH t).1
  · obtain ⟨X,Y,H,hX,hY,hH,hw⟩ := witnesses_exist z (t := t+Real.pi)
      ⟨by linarith only [ht.1],by linarith only [ht₀]⟩
    rw [← he, ← neg_neg (cis t), ← cis_add_pi]
    exact hw.trans (S28.witness_le_supportCost hz hK hX hY hH (t+Real.pi)).2

theorem upper_bound (z : Icc (1/4 : ℝ) S28.e27) :
    optimum z ≤ ENNReal.ofReal (S28.s27Length z (branchAngles z).1 (branchAngles z).2) := by
  rw [← length_candidate]
  exact sInf_le ⟨candidate z,candidate_escapes z,candidate_rectifiable z,rfl⟩

end Bellman.SO2.S27
