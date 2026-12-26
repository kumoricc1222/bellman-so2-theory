import Bellman.SO2.S27.BranchBoxes

namespace Bellman.SO2.S27

open Set
open RationalInterval (Expression)
open RationalInterval.Expression
open scoped Bellman.SO2.S28

noncomputable def candidateMass (z : Icc (1/4 : ℝ) S28.e27) : ℝ :=
  let l := (branchAngles z).1
  let q := (branchAngles z).2
  (2*legB z*Real.cos l-legB z*Real.cos q-3*legA z*Real.sin q)/legA z +
    2*(q-entryAngle z l)+4*Real.sin (delta z l)

theorem length_eq_radius_mul_mass (z : Icc (1/4 : ℝ) S28.e27) :
    S28.s27Length z (branchAngles z).1 (branchAngles z).2 = S28.radius z*candidateMass z := rfl

structure AngleBoxes where
  θ : RationalInterval
  l : RationalInterval
  q : RationalInterval

def AngleBoxes.check (Z U : RationalInterval) (g : AngleBoxes) : Bool :=
  S28.angleCheck g.θ bExpr Z U && S28.angleCheck g.l (0-uExpr) Z U &&
    S28.angleCheck g.q qSinExpr Z U

private theorem angleCheck_sound {I Z U : RationalInterval} {e : Expression}
    {z u θ : ℝ} (hZ : Z.Contains z) (hU : U.Contains u)
    (hθ : θ ∈ Icc (-(Real.pi/2)) (Real.pi/2)) (htrig : e.value z u = Real.sin θ)
    (hc : S28.angleCheck I e Z U = true) : I.Contains θ := by
  simp only [S28.angleCheck,Bool.and_eq_true_iff] at hc
  obtain ⟨hlo,hhi⟩ : |I.lo| ≤ 1 ∧ |I.hi| ≤ 1 := of_decide_eq_true hc.1.1
  have hs1 := (sinInterval_sound hlo).2.trans_lt (lt_of_gridLo hZ hU hc.1.2)
  have hs2 := (lt_of_gridHi hZ hU hc.2).trans_le (sinInterval_sound hhi).1
  rw [htrig] at hs1 hs2
  have mem (x : ℚ) (hx : |x| ≤ 1) : (x : ℝ) ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
    have hx' : |(x : ℝ)| ≤ 1 := by exact_mod_cast hx
    exact ⟨by linarith only [(abs_le.mp hx').1,Real.two_le_pi],
      by linarith only [(abs_le.mp hx').2,Real.two_le_pi]⟩
  exact ⟨((Real.strictMonoOn_sin.lt_iff_lt (mem _ hlo) hθ).mp hs1).le,
    ((Real.strictMonoOn_sin.lt_iff_lt hθ (mem _ hhi)).mp hs2).le⟩

private theorem qSin_value (z : Icc (1/4 : ℝ) S28.e27) :
    qSinExpr.value z (branchU z) = Real.sin (branchAngles z).2 := by
  rw [(trig_of_branch z).2.2.1]
  simp [qSinExpr,qCoord,Expression.value,zExpr,uExpr,aExpr,dExpr,ScalarRoot.a,ScalarRoot.d,mul_assoc,pow_two]

private theorem lambda_value (z : Icc (1/4 : ℝ) S28.e27) :
    lambdaExpr.value z (branchU z) =
      (2*legB z*Real.cos (branchAngles z).1-legB z*Real.cos (branchAngles z).2-
        3*legA z*Real.sin (branchAngles z).2)/legA z := by
  have tr := trig_of_branch z
  rw [tr.2.1,tr.2.2.1,tr.2.2.2]
  simp [lambdaExpr,qCosExpr,qSinExpr,qCosine,qCoord,Expression.value,zExpr,uExpr,aExpr,bExpr,
    dExpr,vExpr,ScalarRoot.a,ScalarRoot.b,ScalarRoot.d,ScalarRoot.v,legA,legB,mul_assoc,pow_two]

private theorem deltaSin_value (z : Icc (1/4 : ℝ) S28.e27) :
    deltaSinExpr.value z (branchU z) = Real.sin (delta z (branchAngles z).1) := by
  have hz : (z : ℝ) ∈ Ioo 0 1 :=
    ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  have hv : deltaSinExpr.value z (branchU z) =
      legA z*branchU z-legB z*ScalarRoot.v (branchU z) := by
    simp [deltaSinExpr,Expression.value,zExpr,uExpr,aExpr,bExpr,vExpr,legA,legB,ScalarRoot.v,pow_two]
  rw [hv]
  unfold delta
  change _ = Real.sin (-S28.theta z-(branchAngles z).1)
  rw [Real.sin_sub,Real.sin_neg,Real.cos_neg,S28.theta_sin hz,S28.theta_cos hz,
    (trig_of_branch z).1,(trig_of_branch z).2.1]
  ring

theorem AngleBoxes.check_sound (z : Icc (1/4 : ℝ) S28.e27) {Z U : RationalInterval} {g : AngleBoxes}
    (hZ : Z.Contains (z : ℝ)) (hU : U.Contains (branchU z)) (hc : g.check Z U = true) :
    g.θ.Contains (S28.theta z) ∧ g.l.Contains (branchAngles z).1 ∧ g.q.Contains (branchAngles z).2 := by
  simp only [AngleBoxes.check,Bool.and_eq_true_iff] at hc
  have hz : (z : ℝ) ∈ Ioo 0 1 :=
    ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  have asinSector (a : ℝ) : Real.arcsin a ∈ Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨Real.neg_pi_div_two_le_arcsin _,Real.arcsin_le_pi_div_two _⟩
  refine ⟨angleCheck_sound (e := bExpr) hZ hU (asinSector _) (S28.theta_sin hz).symm hc.1.1,?_,
    angleCheck_sound hZ hU (asinSector _) (qSin_value z) hc.2⟩
  have h := asinSector (branchU z)
  have hl : (branchAngles z).1 ∈ Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨neg_le_neg h.2,neg_le.mpr h.1⟩
  apply angleCheck_sound hZ hU hl _ hc.1.2
  rw [(trig_of_branch z).1]
  simp [uExpr,Expression.value]

def AngleBoxes.massUpper (Z U : RationalInterval) (g : AngleBoxes) : Option ℚ := do
  let a ← gridBounds (GridInterval.round Z) (GridInterval.round U) lambdaExpr
  let s ← gridBounds (GridInterval.round Z) (GridInterval.round U) deltaSinExpr
  return a.rational.hi + 2*(g.q.hi+g.l.hi+2*g.θ.hi)+4*s.rational.hi

theorem AngleBoxes.massUpper_sound (z : Icc (1/4 : ℝ) S28.e27) {Z U : RationalInterval} {g : AngleBoxes}
    {bound : ℚ} (hz : Z.Contains (z : ℝ)) (hu : U.Contains (branchU z)) (hk : g.check Z U = true)
    (hc : g.massUpper Z U = some bound) :
    candidateMass z ≤ (bound : ℝ) := by
  have h := g.check_sound z hz hu hk
  let X := GridInterval.round Z
  let Y := GridInterval.round U
  change (do let a ← gridBounds X Y lambdaExpr
             let s ← gridBounds X Y deltaSinExpr
             some (a.rational.hi+2*(g.q.hi+g.l.hi+2*g.θ.hi)+4*s.rational.hi)) = some bound at hc
  cases ha : gridBounds X Y lambdaExpr <;> cases hs : gridBounds X Y deltaSinExpr <;>
    simp only [ha,hs,bind,Option.bind,Option.some.injEq,reduceCtorEq] at hc
  subst bound
  have ha' := (grid_sound (GridInterval.round_sound hz) (GridInterval.round_sound hu) _ ha).2
  have hs' := (grid_sound (GridInterval.round_sound hz) (GridInterval.round_sound hu) _ hs).2
  rw [lambda_value] at ha'
  rw [deltaSin_value] at hs'
  unfold candidateMass entryAngle
  push_cast
  have hθ : Real.arcsin (legB z) ≤ (g.θ.hi : ℝ) := h.1.2
  linarith only [ha',hs',hθ,h.2.1.2,h.2.2.2]

end Bellman.SO2.S27
