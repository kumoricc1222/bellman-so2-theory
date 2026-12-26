import Bellman.RightPilot.RefinedCoefficientsData
import Bellman.RightPilot.Coarse

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.RightPilot.Scalar
open Bellman.SO2.RationalInterval.Expression
namespace Bellman.RightPilot.Refined

/-- Outward-rounded enclosure for a scalar expression on a root cell. -/
def boxOf (e : RationalInterval.Expression) (j : Fin 40) : RationalInterval :=
  ((e.gridBounds (GridInterval.round (Z j)) (GridInterval.round (Y j))).getD
    ⟨0, 0⟩).rational

def Lbox := boxOf Scalar.L
def Nbox := boxOf nuExpr
def Ebox := boxOf etaExpr
def Abox := boxOf S27.aExpr
def Bbox := boxOf S27.bExpr

def available (e : RationalInterval.Expression) (j : Fin 40) : Bool :=
  (e.gridBounds (GridInterval.round (Z j)) (GridInterval.round (Y j))).isSome

theorem box_sound (e : RationalInterval.Expression) {j : Fin 40} {z : ℝ}
    (hz : (Z j).Contains z) (h : available e j = true) :
    (boxOf e j).Contains (e.value z (yRoot z)) := by
  have hy := root_window j hz
  unfold available at h
  unfold boxOf
  cases he : e.gridBounds (GridInterval.round (Z j)) (GridInterval.round (Y j)) with
  | none => simp [he] at h
  | some b =>
    simp only [he, Option.getD_some]
    exact grid_sound (GridInterval.round_sound hz) (GridInterval.round_sound hy) e he

end Bellman.RightPilot.Refined
