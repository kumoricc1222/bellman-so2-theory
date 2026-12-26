import Bellman.SO2.S27.BranchBoxes

/-! Tighter scalar boxes compare the residual at the parameter endpoints.
The derivative signs are checked separately on the two vertical edges. -/
namespace Bellman.SO2.S27

open Set
open RationalInterval (Expression)
open RationalInterval.Expression
open scoped Bellman.SO2.S28
open ScalarRoot (a b d v residual)

private def hExpr : Expression := aExpr-bExpr*(3-4*zExpr)*uExpr

private def residualParamDeriv : Expression :=
  hExpr/(bExpr*dExpr) +
  2*bExpr*(0-1/(2*aExpr)-((3-4*zExpr)/(2*bExpr)-4*bExpr)*uExpr)/dExpr +
  4*bExpr*uExpr*uExpr*hExpr/(dExpr*dExpr*dExpr) - 4*aExpr+2*zExpr/aExpr-2 +
  (((2*aExpr-1)/(2*bExpr)-bExpr/aExpr)*uExpr+1/(2*aExpr))/vExpr

private theorem derivative_real {z u : ℝ}
    (hz : z ∈ Icc (1/4 : ℝ) (8/25)) (hu : u ∈ Icc (0:ℝ) (3/4)) :
    HasDerivAt (fun w => residual w u) (residualParamDeriv.value z u) z := by
  have hz0 : 0 < z := by linarith only [hz.1]
  have hz1 : 0 < 1-z := by linarith only [hz.2]
  have hu₂ : u^2 ≤ (3/4)^2 := (sq_le_sq₀ hu.1 (by norm_num)).mpr hu.2
  have hd0 : 0 < 1-4*z*u^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hu₂ hz0.le,hz.2]
  have hv0 : 0 < 1-u^2 := by linarith only [hu₂]
  have ha : 0 < a z := Real.sqrt_pos.2 hz1
  have hb : 0 < b z := Real.sqrt_pos.2 hz0
  have hd : 0 < d z u := Real.sqrt_pos.2 hd0
  have hv : 0 < v u := Real.sqrt_pos.2 hv0
  have hz' : HasDerivAt (fun w : ℝ => w) 1 z := hasDerivAt_id z
  have ha' : HasDerivAt a (-1/(2*a z)) z := by
    simpa [a] using (hz'.const_sub 1).sqrt hz1.ne'
  have hb' : HasDerivAt b (1/(2*b z)) z := by
    simpa [b] using hz'.sqrt hz0.ne'
  have hd' : HasDerivAt (fun w => d w u) (-2*u^2/d z u) z := by
    have hd1 : 1-4*u^2*z ≠ 0 := by
      rw [show 1-4*u^2*z = 1-4*z*u^2 by ring]
      exact hd0.ne'
    convert ((hz'.const_mul (4*u^2)).const_sub 1).sqrt hd1 using 1
    · funext w
      unfold d
      congr 1
      ring
    · simp only [d]
      rw [show 1-4*u^2*z = 1-4*z*u^2 by ring]
      field_simp [hd.ne',show Real.sqrt (1-4*z*u^2) ≠ 0 from hd.ne']
      ring
  have hg' := ha'.sub ((hb'.mul ((hz'.const_mul 4).const_sub 3)).mul_const u)
  have hfirst := ((hb'.const_mul 2).mul hg').div hd' hd.ne'
  have hsecond := (ha'.const_mul 4).mul hz'
  have hthird := (ha'.pow 2).const_mul 2
  have hlast := ((((ha'.const_mul 2).sub_const 1).mul hb').mul_const u).sub ha'
  have h := ((hfirst.sub hsecond).add hthird).add (hlast.div_const (v u))
  convert h using 1
  simp [residualParamDeriv,hExpr,Expression.value,zExpr,uExpr,aExpr,bExpr,dExpr,vExpr,
    show Real.sqrt (1-z) = a z from rfl,show Real.sqrt z = b z from rfl,
    show Real.sqrt (1-u*u) = v u by unfold v; rw [pow_two],
    show Real.sqrt (1-4*z*u*u) = d z u by unfold d; rw [pow_two]; ring_nf]
  field_simp [ha.ne',hb.ne',hd.ne',hv.ne']
  ring

private theorem antitone_on_box {Z : RationalInterval} {x : ℚ}
    (hb : (1/4:ℚ) ≤ Z.lo ∧ Z.hi ≤ 8/25) (hx : (0:ℚ) ≤ x ∧ x ≤ 3/4)
    (h : residualParamDeriv.gridHi Z (RationalInterval.point x) 0 = true) :
    StrictAntiOn (fun z => residual z (x:ℝ)) (Icc (Z.lo:ℝ) (Z.hi:ℝ)) := by
  have hx' : (x:ℝ) ≤ ((3/4:ℚ):ℝ) := Rat.cast_le.mpr hx.2
  have hu : (x:ℝ) ∈ Icc 0 (3/4) := ⟨by exact_mod_cast hx.1,by simpa using hx'⟩
  have hb' : Icc (Z.lo:ℝ) (Z.hi:ℝ) ⊆ Icc (1/4:ℝ) (8/25) := fun _ hz =>
    ⟨(show (1/4:ℝ) ≤ Z.lo by
        have h : ((1/4:ℚ):ℝ) ≤ (Z.lo:ℝ) := Rat.cast_le.mpr hb.1
        simpa using h).trans hz.1,
      hz.2.trans (show (Z.hi:ℝ) ≤ 8/25 by
        have h : (Z.hi:ℝ) ≤ ((8/25:ℚ):ℝ) := Rat.cast_le.mpr hb.2
        simpa using h)⟩
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun z hz => (derivative_real (hb' hz) hu).continuousAt.continuousWithinAt
  intro z hz
  have hmem := interior_subset hz
  rw [(derivative_real (hb' hmem) hu).deriv]
  simpa only [Rat.cast_zero] using lt_of_gridHi hmem (RationalInterval.point_contains x) h

def sharpRootCheck (Z U : RationalInterval) : Bool :=
  decide ((1/4:ℚ) ≤ Z.lo ∧ Z.hi ≤ 8/25 ∧ 0 ≤ U.lo ∧ U.lo^2 ≤ 1/2 ∧ 0 ≤ U.hi ∧ U.hi ≤ 3/4) &&
    bExpr.gridHi Z (RationalInterval.point 0) U.hi &&
    residualParamDeriv.gridHi Z (RationalInterval.point U.lo) 0 &&
    residualParamDeriv.gridHi Z (RationalInterval.point U.hi) 0 &&
    residualExpr.gridLo (RationalInterval.point Z.hi) (RationalInterval.point U.lo) 0 &&
    residualExpr.gridHi (RationalInterval.point Z.lo) (RationalInterval.point U.hi) 0

theorem sharpRootCheck_sound (z : Icc (1/4 : ℝ) S28.e27) {Z U : RationalInterval}
    (hZ : Z.Contains (z:ℝ)) (h : sharpRootCheck Z U = true) : U.Contains (branchU z) := by
  have h1 : (z:ℝ) ≤ 8/25 := by linarith only [z.2.2,S28.e27_mem_Ioo.2]
  have hroot := branchU_spec z
  have hresEq (w u : ℝ) : residualExpr.value w u = residual w u := by
    simp [residualExpr,zExpr,uExpr,aExpr,bExpr,vExpr,dExpr,Expression.value,residual,
      ScalarRoot.a,ScalarRoot.b,ScalarRoot.d,ScalarRoot.v,pow_two,mul_assoc]
  simp only [sharpRootCheck,Bool.and_eq_true_iff] at h
  obtain ⟨hzlo,hzhi,hlo0,hlo2,hhi0,hhib⟩ :
      (1/4:ℚ) ≤ Z.lo ∧ Z.hi ≤ 8/25 ∧ 0 ≤ U.lo ∧ U.lo^2 ≤ 1/2 ∧ 0 ≤ U.hi ∧ U.hi ≤ 3/4 :=
    of_decide_eq_true h.1.1.1.1.1
  have hlot : (U.lo : ℝ)^2 ≤ 1/2 := by
    calc
      (U.lo : ℝ)^2 = ((U.lo^2 : ℚ):ℝ) := (Rat.cast_pow _ _).symm
      _ ≤ ((1/2:ℚ):ℝ) := Rat.cast_le.mpr hlo2
      _ = 1/2 := by norm_num
  have hloB : U.lo ≤ 3/4 := by
    have he : (U.lo : ℝ) ≤ 3/4 := (sq_le_sq₀ (by exact_mod_cast hlo0) (by norm_num)).mp (by
      linarith only [hlot])
    have h' : (U.lo:ℝ) ≤ ((3/4:ℚ):ℝ) := by simpa using he
    exact Rat.cast_le.mp h'
  have hlu : (U.lo:ℝ) ≤ ScalarRoot.upper := by
    apply (sq_le_sq₀ (by exact_mod_cast hlo0) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    exact hlot
  have hhi : ScalarRoot.b z < (U.hi : ℝ) :=
    lt_of_gridHi hZ (RationalInterval.point_contains 0) h.1.1.1.1.2
  have antiL := (antitone_on_box ⟨hzlo,hzhi⟩ ⟨hlo0,hloB⟩ h.1.1.1.2).antitoneOn
  have antiH := (antitone_on_box ⟨hzlo,hzhi⟩ ⟨hhi0,hhib⟩ h.1.1.2).antitoneOn
  have hF₀ := lt_of_gridLo (RationalInterval.point_contains Z.hi)
    (RationalInterval.point_contains U.lo) h.1.2
  have hF₁ := lt_of_gridHi (RationalInterval.point_contains Z.lo)
    (RationalInterval.point_contains U.hi) h.2
  rw [hresEq,Rat.cast_zero] at hF₀ hF₁
  have hzEnds : (Z.lo:ℝ) ≤ (Z.hi:ℝ) := hZ.1.trans hZ.2
  have hL := hF₀.trans_le (antiL hZ ⟨hzEnds,le_rfl⟩ hZ.2)
  have hH := (antiH ⟨le_rfl,hzEnds⟩ hZ hZ.1).trans_lt hF₁
  constructor
  · apply le_of_not_gt
    intro hh
    have h' := ScalarRoot.residual_strictAntiOn z.2.1 h1 hroot.1
      (show (U.lo : ℝ) ∈ ScalarRoot.domain z from ⟨hroot.1.1.trans hh.le,hlu⟩) hh
    linarith only [hroot.2,h',hL]
  · apply le_of_not_gt
    intro hh
    have h' := ScalarRoot.residual_strictAntiOn z.2.1 h1
      (show (U.hi : ℝ) ∈ ScalarRoot.domain z from ⟨hhi.le,hh.le.trans hroot.1.2⟩) hroot.1 hh
    linarith only [hroot.2,h',hH]

end Bellman.SO2.S27
