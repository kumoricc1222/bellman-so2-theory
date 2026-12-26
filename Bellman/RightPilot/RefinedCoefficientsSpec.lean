import Bellman.RightPilot.RefinedCoefficientsBoxes

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.RightPilot.Scalar
open Bellman.SO2.RationalInterval.Expression
namespace Bellman.RightPilot.Refined

def Pexpr : RationalInterval.Expression :=
  .mul (.sub (.const 1) S27.zExpr) Scalar.L
def Hexpr : RationalInterval.Expression := .sub Pexpr etaExpr
def Dexpr : RationalInterval.Expression := .sub (.mul (.const 2) etaExpr) Pexpr

theorem P_val (z y : ℝ) :
    Pexpr.value z y = (1-z) * (lam1 z y + lam2 z y) := by
  simp only [Pexpr, RationalInterval.Expression.value, Scalar.L_val, S27.zExpr]
  norm_num

theorem H_val (z y : ℝ) :
    Hexpr.value z y = (1-z) * (lam1 z y + lam2 z y) - eta z y := by
  simp only [Hexpr, RationalInterval.Expression.value, P_val, Scalar.etaExpr_val]

theorem D_val (z y : ℝ) :
    Dexpr.value z y = 2 * eta z y - (1-z) * (lam1 z y + lam2 z y) := by
  simp only [Dexpr, RationalInterval.Expression.value, P_val, Scalar.etaExpr_val,
    Rat.cast_ofNat]

def boxesOK (j : Fin 40) : Bool :=
  available Scalar.L j && available nuExpr j && available etaExpr j &&
    available S27.aExpr j && available S27.bExpr j

def coeffOK (j : Fin 40) : Bool :=
  Scalar.L.gridLo (Z j) (Y j) (9301/10000) &&
  Scalar.L.gridHi (Z j) (Y j) (9558/10000) &&
  nuExpr.gridLo (Z j) (Y j) (5682/10000) &&
  nuExpr.gridHi (Z j) (Y j) (5831/10000) &&
  etaExpr.gridLo (Z j) (Y j) (4864/10000) &&
  etaExpr.gridHi (Z j) (Y j) (4935/10000) &&
  lam1Expr.gridHi (Z j) (Y j) (95772/100000) &&
  Hexpr.gridHi (Z j) (Y j) (23475/100000) &&
  Dexpr.gridLo (Z j) (Y j) (255/1000) && boxesOK j

end Bellman.RightPilot.Refined
