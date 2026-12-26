import Bellman.SO2.RationalInterval
import Bellman.SO2.S28.ScalarData

/-! Exact interval tests used by the S28 scalar certificate. -/

namespace Bellman.SO2.S28

open Set
open RationalInterval (Expression)
open RationalInterval.Expression

scoped instance : OfNat Expression n := ⟨.const n⟩
scoped instance : Add Expression := ⟨.add⟩
scoped instance : Sub Expression := ⟨.sub⟩
scoped instance : Mul Expression := ⟨.mul⟩
scoped instance : Div Expression := ⟨.div⟩

def Z : Expression := .parameter
def S : Expression := .root
def A : Expression := (1-Z).sqrt
def B : Expression := Z.sqrt
def Dq : Expression := (1-4*Z*(S*S)).sqrt
def Cp : Expression := (1-S*S).sqrt
def Sq : Expression := 2*Z*S-A*Dq
def Cq : Expression := A*(2*B*S)+B*Dq

def res : Expression :=
  2*B*(A-B*(3-4*Z)*S)/Dq - 4*A*Z + (A-B*S)/Cp

def sinDelta : Expression := Sq*Cp+Cq*S
def cosDelta : Expression := Cq*Cp-Sq*S
def deltaUpper : Expression := 2*sinDelta/(1+cosDelta)

def forestMassExpr : Expression := (2*B*Cp+(3-4*Z)*Dq)/A-8*Z*S
def massUpper : Expression := forestMassExpr+2*deltaUpper

def cosQTheta : Expression := A*Cq-B*Sq
def sinHalf : Expression := ((1-cosQTheta)/2).sqrt
def cosHalf : Expression := ((1+cosQTheta)/2).sqrt

def margins : List Expression :=
  [0-Sq-A*deltaUpper, forestMassExpr+4*Sq, 1-4*sinHalf,
   2*(B*cosDelta-A*sinDelta)-(A+B)*deltaUpper,
   2*(A*cosDelta-B*sinDelta)-(A+B)*deltaUpper,
   cosHalf*Cp-sinHalf*S-A*deltaUpper*sinHalf]

def ScalarRow.params (row : ScalarRow) : RationalInterval :=
  ⟨(row.zLow : ℚ)/20000, (row.zHigh : ℚ)/20000⟩

def ScalarRow.roots (row : ScalarRow) : RationalInterval :=
  ⟨(row.sLow : ℚ)/100000, (row.sHigh : ℚ)/100000⟩

def ScalarRow.weights (row : ScalarRow) : ForestWeights :=
  ⟨(row.first : ℚ)/100000, (row.second : ℚ)/100000, (row.split : ℚ)/100000⟩

def ScalarRow.check (row : ScalarRow) : Bool :=
  let Zr := row.params
  let Sr := row.roots
  let Sl := RationalInterval.point Sr.lo
  let Sh := RationalInterval.point Sr.hi
  B.checkLo Zr Sl Sr.lo &&
  res.checkLo Zr Sl 0 &&
  res.checkHi Zr Sh 0 &&
  massUpper.checkHi Zr Sr (min row.weights.mass 2 - 1/1000) &&
  row.weights.check Zr.lo Zr.hi bOrders &&
  margins.all (fun m => m.checkLo Zr Sr 0)

end Bellman.SO2.S28
