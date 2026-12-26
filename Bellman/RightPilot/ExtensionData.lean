import Bellman.RightPilot.Coarse
open Set Bellman.SO2 Bellman.SO2.S26
open Bellman.RightPilot.Scalar
open Bellman.SO2.RationalInterval.Expression
namespace Bellman.RightPilot.Extension

def Z (j : Fin 23) : RationalInterval :=
  ⟨(2377 + j.val)/10000, (2378 + j.val)/10000⟩
def Y : Fin 23 → RationalInterval :=
  ![⟨280024/1000000, 280151/1000000⟩,
    ⟨279918/1000000, 280045/1000000⟩,
    ⟨279812/1000000, 279939/1000000⟩,
    ⟨279707/1000000, 279833/1000000⟩,
    ⟨279602/1000000, 279728/1000000⟩,
    ⟨279496/1000000, 279623/1000000⟩,
    ⟨279391/1000000, 279517/1000000⟩,
    ⟨279286/1000000, 279412/1000000⟩,
    ⟨279181/1000000, 279307/1000000⟩,
    ⟨279076/1000000, 279202/1000000⟩,
    ⟨278972/1000000, 279097/1000000⟩,
    ⟨278867/1000000, 278993/1000000⟩,
    ⟨278763/1000000, 278888/1000000⟩,
    ⟨278659/1000000, 278784/1000000⟩,
    ⟨278554/1000000, 278680/1000000⟩,
    ⟨278450/1000000, 278575/1000000⟩,
    ⟨278346/1000000, 278471/1000000⟩,
    ⟨278242/1000000, 278367/1000000⟩,
    ⟨278139/1000000, 278263/1000000⟩,
    ⟨278035/1000000, 278160/1000000⟩,
    ⟨277932/1000000, 278056/1000000⟩,
    ⟨277828/1000000, 277953/1000000⟩,
    ⟨277725/1000000, 277849/1000000⟩]

def ok (j : Fin 23) : Bool :=
  (yRootBoxCheck (.point (Z j).lo) (Y j) && yRootBoxCheck (.point (Z j).hi) (Y j)) &&
  lam2Expr.gridHi (Z j) (Y j) 0 &&
  L.gridLo (Z j) (Y j) (92/100) &&
  L.gridHi (Z j) (Y j) (96/100) &&
  nuExpr.gridLo (Z j) (Y j) (56/100) &&
  nuExpr.gridHi (Z j) (Y j) (585/1000) &&
  etaExpr.gridLo (Z j) (Y j) (48/100) &&
  etaExpr.gridHi (Z j) (Y j) (494/1000)



end Bellman.RightPilot.Extension
