import Bellman.SO2.ComplexInterval
import Bellman.SO2.Model

open Bellman.SO2
namespace Bellman.RightPilot.Arc25

structure Geo where
  a : GridInterval
  b : GridInterval
  P : ComplexInterval
  B : ComplexInterval
  D : ComplexInterval
  r : GridInterval
  cr : GridInterval
  sr : GridInterval
  third : GridInterval
  fourth : GridInterval

def Geo.Contains (G : Geo) (z : ℝ) (P B D : ℂ) (r third fourth : ℝ) : Prop :=
  G.a.Contains (legA z) ∧ G.b.Contains (legB z) ∧ G.P.Contains P ∧
  G.B.Contains B ∧ G.D.Contains D ∧ G.r.Contains r ∧ G.cr.Contains (Real.cos r) ∧
  G.sr.Contains (Real.sin r) ∧ G.third.Contains third ∧ G.fourth.Contains fourth

end Bellman.RightPilot.Arc25
