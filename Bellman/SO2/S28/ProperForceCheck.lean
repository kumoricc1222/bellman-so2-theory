import Bellman.SO2.ZonotopeCheck
import Bellman.SO2.S28.ProperRootBoxes

/-! Exact integer computations for the first and last proper atom groups. -/
namespace Bellman.SO2.S28

open RationalInterval.Expression

def ProperRow.width (r : ProperRow) : ℚ := r.qBox.hi-r.pBox.lo

def pieces : ℕ := 12

def ProperRow.binWidth (r : ProperRow) : ℚ := r.width/pieces

def ProperRow.midpoint (r : ProperRow) (i : ℕ) : ℚ :=
  r.pBox.lo+((i : ℚ)+1/2)*r.binWidth

structure ForceBoxes where
  a : GridInterval
  b : GridInterval
  c : GridInterval
  lambda : GridInterval

def ProperRow.forceBoxes (r : ProperRow) : Option ForceBoxes := do
  let evaluate e := gridBounds (GridInterval.round r.box) (GridInterval.round r.rootBox) e
  let a ← evaluate A
  let b ← evaluate B
  let c ← evaluate (0-2*Sq)
  let l ← evaluate ((2*B*Cp-B*Cq-3*A*Sq)/A)
  return ⟨a,b,c,l⟩

def realBox := ComplexInterval.ofReal

def imagBox (I : GridInterval) : ComplexInterval := ⟨GridInterval.point 0,I⟩

def ForceBoxes.normal (bs : ForceBoxes) : ComplexInterval := ⟨bs.b,bs.a⟩

def ForceBoxes.initialAtoms (bs : ForceBoxes) : List (ComplexInterval × ComplexInterval) :=
  [(imagBox ((bs.lambda.sub bs.c).mul bs.a), imagBox bs.a),
   (realBox ((bs.c.mul bs.b).neg), realBox bs.b)]

def ForceBoxes.terminalAtoms (bs : ForceBoxes) : List (ComplexInterval × ComplexInterval) :=
  [(realBox (((bs.lambda.sub bs.c).mul bs.b).neg), realBox bs.b.neg),
   (imagBox (bs.c.mul bs.a), imagBox bs.a.neg),
   (bs.normal.smul (bs.lambda.sub ((GridInterval.point 2).mul bs.c)), bs.normal)]

def atomSum (atoms : List ComplexInterval) (mask : ℕ) : ComplexInterval :=
  match atoms with
  | [] => realBox (GridInterval.point 0)
  | x :: xs => if mask%2=0 then atomSum xs (mask/2) else x.add (atomSum xs (mask/2))

def ProperRow.bins (r : ProperRow) (bs : ForceBoxes) :
    List (ComplexInterval × ComplexInterval × ComplexInterval) :=
  (List.range pieces).map fun i =>
    let rot := ComplexInterval.atAngle (r.midpoint i)
    let step := GridInterval.point r.binWidth
    ⟨(rot.mul bs.normal).smul step.neg,(rot.mul (realBox bs.b)).smul step.neg,
      (rot.mul (imagBox bs.a)).smul step⟩

def ProperRow.midpointCheck (r : ProperRow) : Bool :=
  (List.range pieces).all (fun i => decide (|r.midpoint i| ≤ 1))

def ProperRow.properForcesWith (r : ProperRow) (bs : ForceBoxes) : Bool :=
  let bins := r.bins bs
  let normals := bins.map Prod.fst
  let horizontal := bins.map (fun x => x.2.1)
  let vertical := bins.map (fun x => x.2.2)
  let gs := normals ++ horizontal ++ vertical
  let err := (((GridInterval.point 1).add bs.a).add bs.b).mul
    (GridInterval.point (r.width^2/(2*pieces)))
  let budget := GridInterval.scale-GridInterval.scale/10000-err.hi
  let hi := bs.a.mul (GridInterval.point r.width)
  let perBin := bs.a.mul (GridInterval.point r.binWidth)
  let checkSide (atoms : List (ComplexInterval × ComplexInterval)) (initial : Bool) :=
    (List.range (2^atoms.length-1)).all fun mask =>
      let atom := atomSum (atoms.map Prod.fst) mask
      let der := atomSum (atoms.map Prod.snd) mask
      let hiAtom := atom.add (der.smul hi)
      let hiG := if initial then normals ++ horizontal ++
        vertical.map (fun g => g.sub (der.smul perBin)) else gs
      ZonotopeCheck.check atom gs budget && ZonotopeCheck.check hiAtom hiG budget
  checkSide bs.initialAtoms true && checkSide bs.terminalAtoms false

def ProperRow.properForceCheck (r : ProperRow) : Bool :=
  decide (0 < r.width) && r.midpointCheck &&
    match r.forceBoxes with
    | none => false
    | some bs => r.properForcesWith bs

end Bellman.SO2.S28
