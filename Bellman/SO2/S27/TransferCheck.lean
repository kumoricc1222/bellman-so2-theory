import Bellman.SO2.S27.MiddleIdentity
import Bellman.SO2.S27.SharpRootBoxes

namespace Bellman.SO2.S27
open Set
open RationalInterval (Expression)
open RationalInterval.Expression
open scoped Bellman.SO2.S28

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

structure TransferBox where
  Z : RationalInterval
  U : RationalInterval
  angles : AngleBoxes

def TransferBox.check (r : TransferBox) : Bool :=
  let width := r.angles.q.hi + r.angles.l.hi + 2*r.angles.θ.hi
  (rootBoxCheck r.Z r.U || sharpRootCheck r.Z r.U) && r.angles.check r.Z r.U &&
  qSinExpr.gridHi r.Z r.U (-width) && (lambdaExpr+2*qSinExpr).gridLo r.Z r.U 0 &&
  (2*aExpr*deltaSinExpr+2*qSinExpr).gridHi r.Z r.U (-width)

/-- Interval verification of the middle translation budget and the two
forest masses, using an upper bound for the whole arc width. -/
theorem TransferBox.sound (z : Icc (1/4 : ℝ) S28.e27) {r : TransferBox}
    (hz : r.Z.Contains (z : ℝ)) (h : r.check = true) :
    let l := (branchAngles z).1
    let q := (branchAngles z).2
    let Δ := q-entryAngle z l
    let ν := cornerMass z l
    let c := S28.splitMass q
    legA z * Δ < -Real.sin q ∧ 0 < baseMass z l q-c ∧
      legA z * ν + legA z * Δ < c := by
  simp only [TransferBox.check,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨hroot,hang⟩,hsin⟩,hbase⟩,hν⟩ := h
  have hu : r.U.Contains (branchU z) := by
    rcases Bool.or_eq_true_iff.mp hroot with hh | hh
    · exact rootBoxCheck_sound z hz hh
    · exact sharpRootCheck_sound z hz hh
  have hA := r.angles.check_sound z hz hu hang
  have hq := lt_of_gridHi (e := qSinExpr) hz hu hsin
  have hb := lt_of_gridLo hz hu hbase
  have hv := lt_of_gridHi hz hu hν
  rw [qSin_value] at hq
  change ((0:ℚ):ℝ) < lambdaExpr.value z (branchU z)+2*qSinExpr.value z (branchU z) at hb
  rw [lambda_value,qSin_value,Rat.cast_zero] at hb
  change 2*aExpr.value z (branchU z)*deltaSinExpr.value z (branchU z)+2*qSinExpr.value z (branchU z) < _ at hv
  have hAval : aExpr.value z (branchU z) = legA z := by simp [aExpr,zExpr,Expression.value,legA]
  rw [hAval,deltaSin_value,qSin_value] at hv
  have hd := (arc_angle_order z).1
  have ha := Real.sqrt_le_one.mpr (show 1-(z:ℝ) ≤ 1 by linarith only [z.2.1])
  change let l := (branchAngles z).1; let q := (branchAngles z).2; let Δ := q-entryAngle z l
    legA z*Δ < -Real.sin q ∧ 0 < baseMass z l q - S28.splitMass q ∧
      legA z*cornerMass z l+legA z*Δ < S28.splitMass q
  dsimp only
  have hwidth : (branchAngles z).2-entryAngle z (branchAngles z).1 ≤
      ((r.angles.q.hi + r.angles.l.hi + 2*r.angles.θ.hi : ℚ) : ℝ) := by
    push_cast
    have hθ := hA.1.2
    have hl := hA.2.1.2
    have hq := hA.2.2.2
    unfold S28.theta at hθ
    unfold entryAngle
    linarith only [hθ,hl,hq]
  have hm := (mul_le_of_le_one_left (sub_nonneg.mpr hd) ha).trans hwidth
  change legA z * ((branchAngles z).2-entryAngle z (branchAngles z).1) ≤ _ at hm
  rw [Rat.cast_neg] at hq hv
  unfold baseMass cornerMass S28.splitMass
  constructor
  · linarith only [hm,hq]
  constructor
  · linarith only [hb]
  · nlinarith only [hv,hm]

end Bellman.SO2.S27
