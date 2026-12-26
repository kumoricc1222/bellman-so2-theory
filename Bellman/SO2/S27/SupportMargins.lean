import Bellman.SO2.S27.Candidate

namespace Bellman.SO2.S27
open Set
open ScalarRoot (b v upper)

private theorem radius_sq {z : ℝ} (hz : z ∈ Ioo 0 1) :
    (S28.radius z)^2 = z*(1-z) := by
  rw [S28.radius,mul_pow,legA_sq hz.2.le,legB_sq hz.1.le,mul_comm]

/-- The three bounds needed at the switches to endpoint and vertex witnesses. -/
theorem endpoint_margins (z : Icc (1/4 : ℝ) S28.e27) :
    let l := (branchAngles z).1
    let q := (branchAngles z).2
    let R := S28.radius z
    max (legB z) R ≤ (S28.endPoint z q).im ∧
      R ≤ z+(legA z)^2*(S28.oppositeCorner z q).im-(firstVertex z l q).im := by
  let l := (branchAngles z).1
  let q := (branchAngles z).2
  let A := legA z
  let B := legB z
  let u := branchU z
  let C := v u
  let R := S28.radius z
  let D := S28.endPoint z q
  let δ := delta z l
  let e := vertexOffset z l
  let V := firstVertex z l q
  have hz := z.2.1
  have hzu : (z:ℝ) ≤ 3104/10000 := by linarith only [z.2.2,S28.e27_mem_Ioo.2]
  have hz0 : 0 < (z:ℝ) := by linarith only [hz]
  have hz1 : (z:ℝ) < 1 := by linarith only [hzu]
  have hA : A^2 = 1-z := legA_sq hz1.le
  have hB : B^2 = z := legB_sq hz0.le
  have ha : 0 < A := legA_pos hz1
  have hb : 0 < B := legB_pos hz0
  have hAa : (83/100:ℝ) ≤ A := (sq_le_sq₀ (by norm_num) ha.le).mp (by linarith only [hA,hzu])
  have hAu : A ≤ 867/1000 := (sq_le_sq₀ ha.le (by norm_num)).mp (by linarith only [hA,hz])
  have hBu : B ≤ 56/100 := (sq_le_sq₀ hb.le (by norm_num)).mp (by linarith only [hB,hzu])
  have hu : B ≤ u := (branchU_spec z).1.1
  have hu₂ : u^2 ≤ 1/2 := by
    have h := (sq_le_sq₀ (hb.le.trans hu) (Real.sqrt_nonneg _)).mpr (branchU_spec z).1.2
    simpa only [ScalarRoot.upper,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)] using h
  have hC : C^2 = 1-u^2 := Real.sq_sqrt (by linarith only [hu₂])
  have hc : 0 < C := Real.sqrt_pos.2 (by linarith only [hu₂])
  have hCA : C ≤ A := (sq_le_sq₀ hc.le ha.le).mp (by
    have h := (sq_le_sq₀ hb.le (hb.le.trans hu)).mpr hu
    linarith only [h,hC,hA,hB])
  have hcB : (707/1000:ℝ) ≤ C :=
    (sq_le_sq₀ (by norm_num) hc.le).mp (by linarith only [hC,hu₂])
  have hRC : 0 ≤ R := mul_nonneg ha.le hb.le
  have hcos : Real.cos l = C := (trig_of_branch z).2.1
  have hsin : Real.sin l = -u := (trig_of_branch z).1
  have hθcos : Real.cos (Real.arcsin (legB z)) = A := by
    rw [Real.cos_arcsin,legB_sq hz0.le]; rfl
  have hθsin : Real.sin (Real.arcsin (legB z)) = B :=
    Real.sin_arcsin (by change -1 ≤ B; linarith only [hb]) (by change B ≤ 1; linarith only [hBu])
  have hcosδ : Real.cos δ = A*C+B*u := by
    dsimp only [δ,delta]
    rw [Real.cos_sub,Real.cos_neg,Real.sin_neg,hθcos,hθsin,hcos,hsin]
    ring
  have hDiv : B/A ≤ u/C := (div_le_div_iff₀ ha hc).mpr
    ((mul_le_mul_of_nonneg_left hCA hb.le).trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hu ha.le))
  have hD : D.im = 2*A^3+z-A^2/C + ((2*A-1)*R)*(u/C) := by
    have h := (branch_solves_contacts z).2
    change B*S28.xForAngle z q*Real.cos l+z*Real.sin l+R*(2*Real.cos δ-1)=0 at h
    rw [hcos,hsin,hcosδ] at h
    change -A*S28.xForAngle z q+z = _
    rw [show R=A*B from rfl] at h ⊢
    apply mul_right_cancel₀ hb.ne'
    field_simp [hc.ne']
    linear_combination -A*h+(A*u)*hB
  have hterm : ((2*A-1)*R)*(B/A) = (2*A-1)*z := by
    rw [show R=A*B from rfl]
    field_simp [ha.ne']
    linear_combination (2*A-1)*A*hB
  have hAL : A^2/C ≤ (283/200:ℝ)*A^2 := by
    apply (div_le_iff₀ hc).mpr
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (283/200)*C by linarith only [hcB])
      (sq_nonneg A)
    nlinarith only [h]
  have hLower : 2*A-(283/200)*A^2 ≤ D.im := by
    have h := mul_le_mul_of_nonneg_left hDiv
      (mul_nonneg (show 0 ≤ 2*A-1 by linarith only [hAa]) hRC)
    rw [hterm] at h
    rw [hD]
    have hlin : 2*A^3+z+(2*A-1)*z = 2*A := by linear_combination 2*A*hA
    linarith only [h,hAL,hlin]
  have concave (x : ℝ) (hax : A ≤ x) (hx : (83/100:ℝ) ≤ x) :
      2*x-(283/200)*x^2 ≤ D.im := by
    have h := mul_nonneg (sub_nonneg.mpr hax)
      (show 0 ≤ (283/200:ℝ)*(x+A)-2 by linarith only [hAa,hx])
    exact (show 2*x-(283/200)*x^2 ≤ 2*A-(283/200)*A^2 by nlinarith only [h]).trans hLower
  have hFloor := concave (867/1000) hAu (by norm_num)
  have radius_bound {x : ℝ} (hx : (z:ℝ) ≤ x) (hx' : x ≤ 1/2) :
      R^2 ≤ x*(1-x) := by
    rw [show R^2 = z*(1-z) from radius_sq ⟨hz0,hz1⟩]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ 1-x-(z:ℝ) by linarith only [hx,hx'])]
  have rd : R ≤ 1/2 := (sq_le_sq₀ hRC (by norm_num)).mp (by
    linarith only [radius_bound hzu (by norm_num)])
  change max B R ≤ D.im ∧ R ≤ _
  refine ⟨max_le (hBu.trans (by linarith only [hFloor])) (rd.trans (by linarith only [hFloor])),?_⟩
  obtain ⟨hθ,hθl,hl,hpq,hqn⟩ := branch_angle_constraints z
  have hd : δ ∈ Icc 0 (Real.pi/2) :=
    ⟨by change 0 ≤ -Real.arcsin (legB z)-l; linarith only [hθl],
      by change -Real.arcsin (legB z)-l ≤ Real.pi/2; linarith only [hθ,hl,Real.pi_pos]⟩
  have hsδ : 0 ≤ Real.sin δ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hd.1 (by linarith only [hd.2,Real.pi_pos])
  have hcδ : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith only [hd.1,Real.pi_pos],hd.2⟩
  have hsinδ : Real.sin δ = A*u-B*C := by
    dsimp only [δ,delta]
    rw [Real.sin_sub,Real.sin_neg,Real.cos_neg,hθcos,hθsin,hcos,hsin]
    ring
  have hUm : u ≤ 708/1000 := (sq_le_sq₀ (hb.le.trans hu) (by norm_num)).mp (by linarith only [hu₂])
  have hVu : V.im = z*(1-A)+e*A := by
    change (S28.arcPoint z q (-Real.arcsin (legB z))+e • tangent (-Real.arcsin (legB z))).im = _
    simp only [S28.arcPoint,arcAt,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,S28.arcCenter,cis_im,Complex.smul_im,tangent_im,smul_eq_mul,
      Real.sin_neg,Real.cos_neg,hθcos,hθsin,S28.radius]
    linear_combination -A*hB
  have hq0 : q ∈ Ioo (-(Real.pi/2)) 0 := by
    refine ⟨?_,hqn⟩
    change -2*Real.arcsin (legB z)-l ≤ q at hpq
    linarith only [hpq,hθl,hl,Real.pi_pos]
  have hbV : (S28.firstCorner z q).im ≤ z := by
    have hqs : Real.sin q < 0 := by
      have hi := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hq0.2)
        (by linarith only [hq0.1,Real.pi_pos])
      simpa using hi
    have hqc := S28.cos_pos_of_sector_angle hq0
    change z+R*(Real.sin q/(1+Real.cos q)) ≤ z
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hRC
      (div_nonpos_of_nonpos_of_nonneg hqs.le (by positivity)))
  have he0 : 0 ≤ e := div_nonneg (mul_nonneg hRC hsδ) (by positivity)
  have zone (Zlo Zhi Ahi Blo Rhi Dlo SinHi CosLo TanHi : ℝ)
      (hAhi : Ahi ≤ 1) (hCL : 0 ≤ CosLo) (hDLo : 0 ≤ Dlo)
      (hL : Zlo ≤ z) (hH : (z:ℝ) ≤ Zhi) (hAm : A ≤ Ahi) (hBm : Blo ≤ B)
      (hRm : R ≤ Rhi) (hDm : Dlo ≤ D.im)
      (hSin : Ahi*(708/1000)-Blo*(707/1000) ≤ SinHi)
      (hCos : CosLo^2+SinHi^2 ≤ 1)
      (hTan : SinHi ≤ (1+CosLo)*TanHi)
      (hGate : Rhi ≤ Zlo*(83/100)*(1-Ahi)+(1-Zhi)*Dlo-Rhi*TanHi*Ahi) :
      R ≤ (z:ℝ)*A*(1-A)+A^2*D.im-e*A := by
    have hu1 := mul_le_mul hAm hUm (hb.le.trans hu) (ha.le.trans hAm)
    have hv1 := mul_le_mul hBm hcB (by norm_num : (0:ℝ) ≤ 707/1000) hb.le
    have hsm : Real.sin δ ≤ SinHi := by rw [hsinδ]; linarith only [hu1,hv1,hSin]
    have hcm : CosLo ≤ Real.cos δ := (sq_le_sq₀ hCL hcδ).mp (by
      nlinarith only [hCos,Real.sin_sq_add_cos_sq δ,(sq_le_sq₀ hsδ (hsδ.trans hsm)).mpr hsm])
    have ht : 0 ≤ TanHi := nonneg_of_mul_nonneg_right (hsδ.trans (hsm.trans hTan)) (by linarith only [hCL])
    have hTan' : Real.sin δ ≤ (1+Real.cos δ)*TanHi :=
      hsm.trans (hTan.trans (mul_le_mul_of_nonneg_right (add_le_add_left hcm 1) ht))
    have hE : e ≤ Rhi*TanHi := by
      change R*Real.sin δ/(1+Real.cos δ) ≤ _
      refine (div_le_iff₀ (by positivity)).mpr ?_
      have hi := mul_le_mul hRm hTan' hsδ (hRC.trans hRm)
      nlinarith only [hi]
    have hEa : e*A ≤ Rhi*TanHi*Ahi := mul_le_mul hE hAm ha.le (he0.trans hE)
    have hZD : (1-Zhi)*Dlo ≤ A^2*D.im :=
      mul_le_mul (by linarith only [hA,hH]) hDm hDLo (sq_nonneg A)
    have hZ0 := mul_le_mul hL hAa (by norm_num : (0:ℝ) ≤ 83/100) hz0.le
    have hZ1 := mul_le_mul hZ0 (sub_le_sub_left hAm 1) (sub_nonneg.mpr hAhi) (mul_nonneg hz0.le ha.le)
    exact hRm.trans (hGate.trans (by linarith only [hEa,hZD,hZ1]))
  have hExtra : R ≤ (z:ℝ)*A*(1-A)+A^2*D.im-e*A := by
    have zc {lo hi a b r d : ℝ} (hl : lo ≤ z) (hh : (z:ℝ) ≤ hi) (hh' : hi ≤ 1/2)
        (h₁ : 1-lo ≤ a^2) (h₂ : b^2 ≤ lo) (h₃ : hi*(1-hi) ≤ r^2)
        (ha₁ : 0 ≤ a) (hb₁ : 0 ≤ b) (hr₁ : 0 ≤ r) (ha₂ : 83/100 ≤ a)
        (hd : d ≤ 2*a-(283/200)*a^2) : A ≤ a ∧ b ≤ B ∧ R ≤ r ∧ d ≤ D.im := by
      have hau := (sq_le_sq₀ ha.le ha₁).mp (by linarith only [hA,hl,h₁])
      exact ⟨hau,(sq_le_sq₀ hb₁ hb.le).mp (by linarith only [hB,hl,h₂]),
        (sq_le_sq₀ hRC hr₁).mp ((radius_bound hh hh').trans h₃),
        hd.trans (concave a hau ha₂)⟩
    by_cases h1 : (z:ℝ) ≤ 285/1000
    · obtain ⟨ha',hb',hr',hd'⟩ := zc (a := 867/1000) (b := 1/2) (r := 452/1000) (d := 670/1000)
        hz h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact zone (1/4) (285/1000) _ _ _ _ (261/1000) (965/1000) (133/1000)
        (by norm_num) (by norm_num) (by norm_num) hz h1 ha' hb' hr' hd'
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · by_cases h2 : (z:ℝ) ≤ 3/10
      · have hl' := (lt_of_not_ge h1).le
        obtain ⟨ha',hb',hr',hd'⟩ := zc (a := 846/1000) (b := 533/1000) (r := 459/1000) (d := 679/1000)
          hl' h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        exact zone (285/1000) (3/10) _ _ _ _ (223/1000) (974/1000) (113/1000)
          (by norm_num) (by norm_num) (by norm_num) hl' h2 ha' hb' hr' hd'
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have hl' := (lt_of_not_ge h2).le
        obtain ⟨ha',hb',hr',hd'⟩ := zc (a := 837/1000) (b := 547/1000) (r := 463/1000) (d := 682/1000)
          hl' hzu (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        exact zone (3/10) (3104/10000) _ _ _ _ (206/1000) (978/1000) (105/1000)
          (by norm_num) (by norm_num) (by norm_num) hl' hzu ha' hb' hr' hd'
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change R ≤ z+A^2*(D.im-(S28.firstCorner z q).im)-V.im
  rw [hVu]
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_left hbV D.im) (sq_nonneg A)
  have hEq : (z:ℝ)*A*(1-A)+A^2*D.im-e*A =
      z+A^2*(D.im-z)-(z*(1-A)+e*A) := by ring
  rw [hEq] at hExtra
  exact hExtra.trans (by linarith only [h])

end Bellman.SO2.S27
