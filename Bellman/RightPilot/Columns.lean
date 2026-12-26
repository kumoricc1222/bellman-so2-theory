import Bellman.SO2.Model
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Bellman.SO2
noncomputable section
namespace Bellman.RightPilot

/-- Combine a balanced triple using at most one nonzero vector.
This avoids dependency loss when computing interval enclosures. -/
def pick3 (m i j k : ℕ) (u v t : ℂ) : ℂ :=
  if m.testBit i then
    if m.testBit j then (if m.testBit k then 0 else -t)
    else (if m.testBit k then -v else u)
  else
    if m.testBit j then (if m.testBit k then -u else v)
    else (if m.testBit k then t else 0)

def pick2 (m i j : ℕ) (v : ℂ) : ℂ :=
  if m.testBit i then (if m.testBit j then 0 else v)
  else (if m.testBit j then -v else 0)

/-- Complex coordinates in the unit frame, with the imaginary coordinate
opposite to the second coordinate of the archived (N,X0) basis. -/
def columns (z σ : ℝ) (m : ℕ) : Fin 5 → ℂ :=
  let a := legA z
  let b := legB z
  let c := Real.cos σ
  let s := Real.sin σ
  ![pick3 m 0 9 4 1 ⟨-(1-z), -(a*b)⟩ ⟨-z, a*b⟩,
    pick3 m 13 3 8 ⟨a*c+b*s, a*s-b*c⟩ ⟨-b*s, b*c⟩ ⟨-a*c, -a*s⟩,
    pick3 m 0 10 5 ⟨a, 0⟩ ⟨0, -b⟩ ⟨-a, b⟩,
    pick2 m 14 0 1, pick2 m 7 8 ⟨-c, -s⟩]

end Bellman.RightPilot
