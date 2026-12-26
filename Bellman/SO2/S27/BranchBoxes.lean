import Bellman.SO2.S27.AtomicBoxes
import Bellman.SO2.S28.ProperRootBoxes

/-! Certificate arithmetic for the scalar S27 root and the resulting
forest directions. Numerical proposals carry no proof obligation. -/
namespace Bellman.SO2.S27

open Set
open RationalInterval (Expression)
open RationalInterval.Expression
open scoped Bellman.SO2.S28

def zExpr : Expression := .parameter
def uExpr : Expression := .root
def aExpr : Expression := (1-zExpr).sqrt
def bExpr : Expression := zExpr.sqrt
def vExpr : Expression := (1-uExpr*uExpr).sqrt
def dExpr : Expression := (1-4*zExpr*uExpr*uExpr).sqrt
def qSinExpr : Expression := 2*zExpr*uExpr-aExpr*dExpr
def qCosExpr : Expression := 2*aExpr*bExpr*uExpr+bExpr*dExpr
def deltaSinExpr : Expression := aExpr*uExpr-bExpr*vExpr
def lambdaExpr : Expression := (2*bExpr*vExpr-bExpr*qCosExpr-3*aExpr*qSinExpr)/aExpr
def residualExpr : Expression :=
  2*bExpr*(aExpr-bExpr*(3-4*zExpr)*uExpr)/dExpr -
    4*aExpr*zExpr + 2*aExpr*aExpr + ((2*aExpr-1)*bExpr*uExpr-aExpr)/vExpr

private theorem res_eq (z u : ℝ) : residualExpr.value z u = ScalarRoot.residual z u := by
  simp [residualExpr,zExpr,uExpr,aExpr,bExpr,vExpr,dExpr,Expression.value,ScalarRoot.residual,
    ScalarRoot.a,ScalarRoot.b,ScalarRoot.d,ScalarRoot.v,pow_two,mul_assoc]

def rootBoxCheck (Z U : RationalInterval) : Bool :=
  decide (0 ≤ U.lo ∧ U.lo^2 ≤ 1/2) &&
    bExpr.gridHi Z (RationalInterval.point 0) U.hi &&
    residualExpr.gridLo Z (RationalInterval.point U.lo) 0 &&
    residualExpr.gridHi Z (RationalInterval.point U.hi) 0

theorem rootBoxCheck_sound (z : Icc (1/4 : ℝ) S28.e27) {Z U : RationalInterval}
    (hZ : Z.Contains (z : ℝ)) (hc : rootBoxCheck Z U = true) :
    U.Contains (branchU z) := by
  have h1 : (z:ℝ) ≤ 8/25 := by linarith only [z.2.2,S28.e27_mem_Ioo.2]
  have hroot := branchU_spec z
  simp only [rootBoxCheck,Bool.and_eq_true_iff] at hc
  obtain ⟨hlo0,hlo2⟩ : 0 ≤ U.lo ∧ U.lo^2 ≤ 1/2 := of_decide_eq_true hc.1.1.1
  have hlu : (U.lo : ℝ) ≤ ScalarRoot.upper := by
    apply (sq_le_sq₀ (by exact_mod_cast hlo0) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]
    calc
      (U.lo : ℝ)^2 = ((U.lo^2 : ℚ) : ℝ) := (Rat.cast_pow _ _).symm
      _ ≤ ((1/2 : ℚ) : ℝ) := Rat.cast_le.mpr hlo2
      _ = 1/2 := by norm_num
  have hhi : ScalarRoot.b z < (U.hi : ℝ) := by
    have hh := lt_of_gridHi hZ (RationalInterval.point_contains 0) hc.1.1.2
    exact hh
  have hF₀ := lt_of_gridLo hZ (RationalInterval.point_contains U.lo) hc.1.2
  have hF₁ := lt_of_gridHi hZ (RationalInterval.point_contains U.hi) hc.2
  rw [res_eq,Rat.cast_zero] at hF₀ hF₁
  constructor
  · apply le_of_not_gt
    intro h
    have h' := ScalarRoot.residual_strictAntiOn z.2.1 h1 hroot.1
      (show (U.lo : ℝ) ∈ ScalarRoot.domain z from ⟨hroot.1.1.trans h.le,hlu⟩) h
    linarith only [hroot.2,h',hF₀]
  · apply le_of_not_gt
    intro h
    have h' := ScalarRoot.residual_strictAntiOn z.2.1 h1
      (show (U.hi : ℝ) ∈ ScalarRoot.domain z from ⟨hhi.le,h.le.trans hroot.1.2⟩) hroot.1 h
    linarith only [hroot.2,h',hF₁]

def forestBoxes (Z U : RationalInterval) : Option ForestBoxes := do
  let get e := gridBounds (GridInterval.round Z) (GridInterval.round U) e
  let a ← get aExpr
  let b ← get bExpr
  let t ← get uExpr
  let c ← get vExpr
  let qs ← get qSinExpr
  let qc ← get qCosExpr
  let n : ComplexInterval := ⟨a,b.neg⟩
  return ⟨a,b,(n.mul n).mul ⟨c,t⟩,⟨qc,qs⟩⟩

theorem forestBoxes_sound (z : Icc (1/4 : ℝ) S28.e27) {Z U : RationalInterval} {bs : ForestBoxes}
    (hZ : Z.Contains (z : ℝ)) (hU : U.Contains (branchU z)) (hc : forestBoxes Z U = some bs) :
    bs.Contains z (branchAngles z).1 (branchAngles z).2 := by
  let get e := gridBounds (GridInterval.round Z) (GridInterval.round U) e
  change (do let a ← get aExpr; let b ← get bExpr; let t ← get uExpr; let c ← get vExpr
             let qs ← get qSinExpr; let qc ← get qCosExpr
             let n : ComplexInterval := ⟨a,b.neg⟩
             some ⟨a,b,(n.mul n).mul ⟨c,t⟩,⟨qc,qs⟩⟩) = some bs at hc
  cases ha : get aExpr <;> cases hb : get bExpr <;> cases ht : get uExpr <;> cases hv : get vExpr <;>
    cases hqs : get qSinExpr <;> cases hqc : get qCosExpr <;>
    simp only [ha,hb,ht,hv,hqs,hqc,bind,Option.bind,Option.some.injEq,reduceCtorEq] at hc
  rename_i Ab Bb Ub Vb Qs Qc
  subst bs
  let l := (branchAngles z).1
  let q := (branchAngles z).2
  let θ := S28.theta z
  have hz : (z:ℝ) ∈ Ioo 0 1 := ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  have htR := grid_sound (GridInterval.round_sound hZ) (GridInterval.round_sound hU) uExpr ht
  have hcR := grid_sound (GridInterval.round_sound hZ) (GridInterval.round_sound hU) vExpr hv
  have hA := grid_sound (GridInterval.round_sound hZ) (GridInterval.round_sound hU) aExpr ha
  have hB := grid_sound (GridInterval.round_sound hZ) (GridInterval.round_sound hU) bExpr hb
  have hQx := grid_sound (GridInterval.round_sound hZ) (GridInterval.round_sound hU) qCosExpr hqc
  have hQy := grid_sound (GridInterval.round_sound hZ) (GridInterval.round_sound hU) qSinExpr hqs
  have tr := trig_of_branch z
  change Real.sin l = -branchU z ∧ Real.cos l = ScalarRoot.v (branchU z) ∧
    Real.sin q = qCoord z (branchU z) ∧ Real.cos q = qCosine z (branchU z) at tr
  have hAv : aExpr.value z (branchU z) = legA z := by simp [aExpr,zExpr,Expression.value,legA]
  have hBv : bExpr.value z (branchU z) = legB z := rfl
  have hVv : vExpr.value z (branchU z) = ScalarRoot.v (branchU z) := by
    simp [vExpr,uExpr,Expression.value,ScalarRoot.v,pow_two]
  rw [hAv] at hA
  rw [hBv] at hB
  rw [hVv] at hcR
  have hNormal : (⟨Ab,Bb.neg⟩ : ComplexInterval).Contains (cis (-θ)) := by
    change Ab.Contains (cis (-S28.theta z)).re ∧ Bb.neg.Contains (cis (-S28.theta z)).im
    exact ⟨by simpa only [cis_re,Real.cos_neg,S28.theta_cos hz] using hA,
      by simpa only [cis_im,Real.sin_neg,S28.theta_sin hz] using GridInterval.neg_sound hB⟩
  have hL : (⟨Vb,Ub⟩ : ComplexInterval).Contains (cis (-l)) := by
    change Vb.Contains (cis (-l)).re ∧ Ub.Contains (cis (-l)).im
    rw [cis_re,Real.cos_neg,tr.2.1,cis_im,Real.sin_neg,tr.1,neg_neg]
    exact ⟨hcR,htR⟩
  refine ⟨hA,hB,?_,?_⟩
  · rw [show entryAngle z l = (-θ+-θ)+(-l) by unfold entryAngle θ S28.theta; ring,
      cis_add,cis_add]
    exact ComplexInterval.mul_sound (ComplexInterval.mul_sound hNormal hNormal) hL
  · change Qc.Contains (cis q).re ∧ Qs.Contains (cis q).im
    rw [cis_re,tr.2.2.2,cis_im,tr.2.2.1]
    exact ⟨by simpa [qCosine,qCosExpr,Expression.value,aExpr,bExpr,dExpr,uExpr,zExpr,
      ScalarRoot.a,ScalarRoot.b,ScalarRoot.d,pow_two,mul_assoc] using hQx,
      by simpa [qCoord,qSinExpr,Expression.value,aExpr,dExpr,uExpr,zExpr,ScalarRoot.a,
        ScalarRoot.d,pow_two,mul_assoc] using hQy⟩

end Bellman.SO2.S27
