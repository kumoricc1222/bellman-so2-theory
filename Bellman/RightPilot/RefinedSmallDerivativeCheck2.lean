import Bellman.RightPilot.RefinedSmallDerivativeBase

open Bellman.SO2 Bellman.SO2.S26 Bellman.RightPilot.Scalar
open Bellman.RightPilot.Refined Bellman.RightPilot.RefinedDerivativeData
open Bellman.RightPilot.RefinedSmallDerivativeBase Bellman.RightPilot.SmallDerivative
namespace Bellman.RightPilot.RefinedDerivativeData

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked2 : ∀ i : Fin 5,
    let j : Fin 40 := ⟨i.val+10, by omega⟩
    Box Scalar.L (Z j) (Y j) (CL j).lo (CL j).hi ∧
    Box nuExpr (Z j) (Y j) (CN j).lo (CN j).hi ∧
    Box etaExpr (Z j) (Y j) (CE j).lo (CE j).hi := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem derivChecked2 : ∀ i : Fin 5, ∀ k : Fin 4, ∀ m ∈ masks,
    let j : Fin 40 := ⟨i.val+10, by omega⟩
    (normDerivBound (bb j k) (ww j k) (dd j) m).hi < 0 := by
  decide +kernel

end Bellman.RightPilot.RefinedDerivativeData
