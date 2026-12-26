import Bellman.SO2.S27.TransferCheck
import Bellman.SO2.UniformArcBins

/-! Exact arithmetic for the proper initial and terminal force boxes. -/
namespace Bellman.SO2.S27

open scoped Bellman.SO2.S28

def TransferBox.properBins (r : TransferBox) : UniformArcBins :=
  ⟨-2*r.angles.θ.hi-r.angles.l.hi,r.angles.q.hi,8⟩

abbrev ProperForceBoxes := S28.ForceBoxes × GridInterval × GridInterval × GridInterval

def properLegBox (r : TransferBox) : Option ProperForceBoxes := do
  let get := RationalInterval.Expression.gridBounds (GridInterval.round r.Z) (GridInterval.round r.U)
  let a ← get aExpr
  let b ← get bExpr
  let c ← get (0-2*qSinExpr-2*aExpr*deltaSinExpr)
  let mass ← get lambdaExpr
  let corner ← get (2*deltaSinExpr)
  let common := (2*bExpr*vExpr-bExpr*qCosExpr)/aExpr
  let first ← get (common-qSinExpr+2*aExpr*deltaSinExpr)
  let last ← get (common+qSinExpr+4*aExpr*deltaSinExpr)
  return (⟨a,b,c,mass⟩,corner,first,last)

def ProperForceBoxes.atoms (boxes : ProperForceBoxes) (initial : Bool) :
    List (ComplexInterval × ComplexInterval) :=
  let (bs,_,first,last) := boxes
  if initial then
    [(S28.imagBox (first.mul bs.a), S28.imagBox bs.a),
     (S28.realBox ((bs.c.mul bs.b).neg), S28.realBox bs.b)]
  else
    [(S28.realBox ((first.mul bs.b).neg), S28.realBox bs.b.neg),
     (S28.imagBox (bs.c.mul bs.a), S28.imagBox bs.a.neg),
     (bs.normal.smul last, bs.normal)]

def ProperForceBoxes.cornerX (boxes : ProperForceBoxes) : ComplexInterval :=
  let (bs,corner,_,_) := boxes
  (⟨bs.a,bs.b.neg⟩ : ComplexInterval).smul (corner.mul bs.b).neg

def ProperForceBoxes.cornerN (boxes : ProperForceBoxes) : ComplexInterval :=
  let (bs,corner,_,_) := boxes
  (⟨(GridInterval.point 2).mul (bs.a.mul bs.b),
    (bs.a.mul bs.a).sub (bs.b.mul bs.b)⟩ : ComplexInterval).smul corner.neg

def ProperForceBoxes.offset (boxes : ProperForceBoxes) (x hyp : Bool) : ComplexInterval :=
  match x,hyp with
  | false,false => S28.realBox (GridInterval.point 0)
  | true,false => boxes.cornerX
  | false,true => boxes.cornerN
  | true,true => boxes.cornerX.add boxes.cornerN

def cornerStates (allowHyp : Bool) : List (Bool × Bool) :=
  if allowHyp then [(false,false),(true,false),(false,true),(true,true)]
  else [(false,false),(true,false)]

def ProperForceBoxes.generators (boxes : ProperForceBoxes) (r : UniformArcBins) :
    List ComplexInterval × List ComplexInterval :=
  let bs := boxes.1
  let d := GridInterval.point r.binWidth
  let dirs := (List.range r.count).map fun j => ComplexInterval.atAngle (r.midpoint j)
  let normal := dirs.map fun rot => (rot.mul bs.normal).smul d.neg
  let x := dirs.map fun rot => (rot.mul (S28.realBox bs.b)).smul d.neg
  let y := dirs.map fun rot => (rot.mul (S28.imagBox bs.a)).smul d
  (normal ++ x,y)

def midpointsGood (r : UniformArcBins) : Bool :=
  (List.range r.count).all fun j => decide (|r.midpoint j| ≤ 1)

def ProperForceBoxes.meshError (boxes : ProperForceBoxes) (r : UniformArcBins) : GridInterval :=
  (((GridInterval.point 1).add boxes.1.a).add boxes.1.b).mul
    (GridInterval.point (r.width^2/(2*r.count)))

def ProperForceBoxes.budget (boxes : ProperForceBoxes) (r : UniformArcBins) : ℤ :=
  GridInterval.scale-GridInterval.scale/10000-(boxes.meshError r).hi

def ProperForceBoxes.checkSideMode (boxes : ProperForceBoxes) (r : UniformArcBins)
    (initial allowHyp zeroOnly : Bool) : Bool :=
  let atoms := boxes.atoms initial
  let (nx,y) := boxes.generators r
  let hi := boxes.1.a.mul (GridInterval.point r.width)
  let perBin := boxes.1.a.mul (GridInterval.point r.binWidth)
  (List.range (2^atoms.length-1)).all fun mask =>
    let atom := S28.atomSum (atoms.map Prod.fst) mask
    let der := S28.atomSum (atoms.map Prod.snd) mask
    let hiY := if initial then y.map (fun g => g.sub (der.smul perBin)) else y
    (cornerStates allowHyp).all fun (x,hyp) =>
      let base := atom.add (boxes.offset x hyp)
      ZonotopeCheck.check base (nx++y) (boxes.budget r) &&
        (zeroOnly || ZonotopeCheck.check (base.add (der.smul hi)) (nx++hiY) (boxes.budget r))

def ProperForceBoxes.checkSide (boxes : ProperForceBoxes) (r : UniformArcBins)
    (initial allowHyp : Bool) : Bool := boxes.checkSideMode r initial allowHyp false

def properZonotopeCheck (r : TransferBox) (includeLateCorner : Bool) : Bool :=
  match properLegBox r with
  | none => false
  | some boxes =>
    let bins := r.properBins
    decide (0 < bins.width) && midpointsGood bins &&
      boxes.checkSide bins true true && boxes.checkSide bins false includeLateCorner

open Set
open RationalInterval (Expression)
open RationalInterval.Expression

/-- The two affine constants are enclosed as single expressions, preserving
the cancellation of the repeated sine term in the old forest weights. -/
theorem properLegBox_sound (z : Icc (1/4 : ℝ) S28.e27) {r : TransferBox}
    (hz : r.Z.Contains (z : ℝ)) (hu : r.U.Contains (branchU z))
    {boxes : ProperForceBoxes}
    (hc : properLegBox r = some boxes) :
    let l := (branchAngles z).1
    let q := (branchAngles z).2
    let ν := cornerMass z l
    let c := S28.splitMass q-legA z*ν
    let L := baseMass z l q
    boxes.1.Contains z c L ∧ boxes.2.1.Contains ν ∧
      boxes.2.2.1.Contains (L-c) ∧ boxes.2.2.2.Contains (L-2*c) := by
  simp only [properLegBox,bind,Option.bind_eq_some,pure,Option.some.injEq] at hc
  obtain ⟨a,ha,b,hb,c,hc,m,hm,ν,hν,f,hf,t,ht,rfl⟩ := hc
  intro l q ν' c' L
  let X := GridInterval.round r.Z
  let U := GridInterval.round r.U
  have hx := GridInterval.round_sound hz
  have hy := GridInterval.round_sound hu
  have hza : (z:ℝ) ∈ Ioo 0 1 :=
    ⟨by linarith only [z.2.1],by linarith only [z.2.2,S28.e27_mem_Ioo.2]⟩
  have hA : aExpr.value z (branchU z) = legA z := by simp [aExpr,zExpr,Expression.value,legA]
  have hB : bExpr.value z (branchU z) = legB z := by simp [bExpr,zExpr,Expression.value,legB]
  have hv : vExpr.value z (branchU z) = Real.cos l := by
    dsimp only [l]
    rw [(trig_of_branch z).2.1]
    simp [vExpr,uExpr,Expression.value,ScalarRoot.v,pow_two]
  have hqs : qSinExpr.value z (branchU z) = Real.sin q := by
    dsimp only [q]
    rw [(trig_of_branch z).2.2.1]
    simp [qSinExpr,qCoord,Expression.value,zExpr,uExpr,aExpr,dExpr,ScalarRoot.a,ScalarRoot.d,mul_assoc,pow_two]
  have hqc : qCosExpr.value z (branchU z) = Real.cos q := by
    dsimp only [q]
    rw [(trig_of_branch z).2.2.2]
    simp [qCosExpr,qCosine,Expression.value,zExpr,uExpr,aExpr,bExpr,dExpr,
      ScalarRoot.a,ScalarRoot.b,ScalarRoot.d,mul_assoc,pow_two]
  have hd : deltaSinExpr.value z (branchU z) = Real.sin (delta z l) := by
    have hv : deltaSinExpr.value z (branchU z) =
        legA z*branchU z-legB z*ScalarRoot.v (branchU z) := by
      simp [deltaSinExpr,Expression.value,zExpr,uExpr,aExpr,bExpr,vExpr,legA,legB,ScalarRoot.v,pow_two]
    rw [hv]
    change _ = Real.sin (-S28.theta z-l)
    rw [Real.sin_sub,Real.sin_neg,Real.cos_neg,S28.theta_sin hza,S28.theta_cos hza]
    dsimp only [l]
    rw [(trig_of_branch z).1,(trig_of_branch z).2.1]
    ring
  have ha := grid_sound hx hy aExpr ha
  have hb := grid_sound hx hy bExpr hb
  have hc := grid_sound hx hy (0-2*qSinExpr-2*aExpr*deltaSinExpr) hc
  have hm := grid_sound hx hy lambdaExpr hm
  have hν := grid_sound hx hy (2*deltaSinExpr) hν
  let common := (2*bExpr*vExpr-bExpr*qCosExpr)/aExpr
  have hf := grid_sound hx hy (common-qSinExpr+2*aExpr*deltaSinExpr) hf
  have ht := grid_sound hx hy (common+qSinExpr+4*aExpr*deltaSinExpr) ht
  rw [hA] at ha
  rw [hB] at hb
  simp only [lambdaExpr,common,Expression.value,Rat.cast_ofNat,Rat.cast_zero,hA,hB,hv,hqs,hqc,hd] at hc hm hν hf ht
  have hmid : (0:ℝ)-2*Real.sin q-2*legA z*Real.sin (delta z l) = c' := by
    dsimp [c',ν',S28.splitMass,cornerMass]
    ring
  have hmass : (2*legB z*Real.cos l-legB z*Real.cos q-3*legA z*Real.sin q)/legA z = L := rfl
  have hfirst : (2*legB z*Real.cos l-legB z*Real.cos q)/legA z-Real.sin q+
      2*legA z*Real.sin (delta z l) = L-c' := by
    dsimp [L,c',ν',baseMass,S28.splitMass,cornerMass]
    field_simp [(legA_pos hza.2).ne']
    ring
  have hlast : (2*legB z*Real.cos l-legB z*Real.cos q)/legA z+Real.sin q+
      4*legA z*Real.sin (delta z l) = L-2*c' := by
    dsimp [L,c',ν',baseMass,S28.splitMass,cornerMass]
    field_simp [(legA_pos hza.2).ne']
    ring
  have hc' : c.Contains (0-2*Real.sin q-2*legA z*Real.sin (delta z l)) := by
    convert hc using 1 <;> push_cast <;> ring
  exact ⟨⟨ha,hb,hmid ▸ hc',hmass ▸ hm⟩,hν,hfirst ▸ hf,hlast ▸ ht⟩

end Bellman.SO2.S27
