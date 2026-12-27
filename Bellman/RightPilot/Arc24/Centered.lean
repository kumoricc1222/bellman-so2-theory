import Bellman.RightPilot.Arc24.Checker

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Centered
open Arc25 GridInterval

abbrev Row := SlopeBox (Fin 3)
def vars (c : Cell) : Fin 4 → Row :=
  ![SlopeBox.var 0 c.Z,SlopeBox.var 1 c.P,SlopeBox.var 2 c.Q,SlopeBox.const (point 0)]

def centerCell (c : Cell) : Cell :=
  ⟨point (Cell.mid c.Z),point (Cell.mid c.P),point (Cell.mid c.Q),⟨0,0⟩⟩

def bound (c : Cell) (f : Formula) : Option GridInterval := do
  let t ← f.run (vars c)
  let u ← f.run (vars (centerCell c))
  let d := centerCell c
  return ((u.val.add ((t.slope 0).mul (c.Z.sub d.Z))).add
    ((t.slope 1).mul (c.P.sub d.P))).add ((t.slope 2).mul (c.Q.sub d.Q))

private theorem pair {c : Cell} {x y : Vec} {f : Formula} {t : Row}
    (ht : f.run (vars c) = some t)
    (hx : c.Z.Contains (x 0) ∧ c.P.Contains (x 1) ∧ c.Q.Contains (x 2))
    (hy : c.Z.Contains (y 0) ∧ c.P.Contains (y 1) ∧ c.Q.Contains (y 2)) :
    t.Encloses x y (f.eval ![x 0,x 1,x 2,0]) (f.eval ![y 0,y 1,y 2,0]) := by
  apply Formula.sound _ ht
  intro i
  fin_cases i
  · exact SlopeBox.var_sound 0 c.Z hx.1 hy.1
  · exact SlopeBox.var_sound 1 c.P hx.2.1 hy.2.1
  · exact SlopeBox.var_sound 2 c.Q hx.2.2 hy.2.2
  · exact SlopeBox.const_sound _ (by simpa using point_sound 0)

theorem bound_sound {c : Cell} {f : Formula} {J : GridInterval} {z χ r : ℝ}
    (hb : bound c f = some J) (hz : c.Z.Contains z)
    (hχ : c.P.Contains χ) (hr : c.Q.Contains r) :
    J.Contains (f.eval ![z,χ,r,0]) := by
  simp only [bound,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hb
  obtain ⟨t,ht,u,hu,rfl⟩ := hb
  let x : Vec := ![z,χ,r]
  let y : Vec := ![(Cell.mid c.Z:ℝ),(Cell.mid c.P:ℝ),(Cell.mid c.Q:ℝ)]
  have mid {A : GridInterval} {p : ℝ} (ha : A.Contains p) : A.Contains (Cell.mid A : ℝ) := by
    rw [Cell.mid_rad] at *
    rw [sub_self,abs_zero]
    exact (abs_nonneg _).trans ha
  have hm : (centerCell c).Z.Contains (y 0) ∧ (centerCell c).P.Contains (y 1) ∧
      (centerCell c).Q.Contains (y 2) := ⟨point_sound _,point_sound _,point_sound _⟩
  have he := pair (x := x) (y := y) ht ⟨hz,hχ,hr⟩ ⟨mid hz,mid hχ,mid hr⟩
  obtain ⟨d,hd,hD⟩ := he.2.2
  have hm' := (pair hu hm hm).1
  have he' := add_sound (add_sound (add_sound hm' (mul_sound (hD 0) (sub_sound hz hm.1)))
    (mul_sound (hD 1) (sub_sound hχ hm.2.1))) (mul_sound (hD 2) (sub_sound hr hm.2.2))
  convert he' using 1
  simp only [Secant, Fin.sum_univ_three] at hd
  change f.eval ![x 0,x 1,x 2,0] = f.eval ![y 0,y 1,y 2,0] +
    d 0*(x 0-y 0) + d 1*(x 1-y 1) + d 2*(x 2-y 2)
  linarith only [hd]

/-- Subtract a linear combination of the residuals. The two multipliers
are a heuristic for tightness and need no invertibility assumption. -/
def corrected (c : Cell) (f : Formula) : Option Formula := do
  let a ← (Equations.residual 0).run (vars c)
  let b ← (Equations.residual 1).run (vars c)
  let g ← f.run (vars c)
  let p := fun t : Row => Cell.mid (t.slope 1)
  let q := fun t : Row => Cell.mid (t.slope 2)
  let det := p a*q b - p b*q a
  let l := (p g*q b - p b*q g)/det
  let m := (p a*q g - p g*q a)/det
  return .sub (.sub f (.mul (.lit l) (Equations.residual 0)))
    (.mul (.lit m) (Equations.residual 1))

def enclosure (c : Cell) (f : Formula) : Option GridInterval := do
  let g ← corrected c f
  bound c g

theorem sound {c : Cell} {f : Formula} {J : GridInterval} {z χ r : ℝ}
    (hb : enclosure c f = some J) (hz : c.Z.Contains z)
    (hχ : c.P.Contains χ) (hr : c.Q.Contains r)
    (hf : Equations.system z ![χ,r,0] = 0) : J.Contains (f.eval ![z,χ,r,0]) := by
  simp only [enclosure,corrected,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hb
  obtain ⟨g,⟨a,_,b,_,t,_,rfl⟩,he⟩ := hb
  have hh := bound_sound he hz hχ hr
  have h (i : Fin 3) : Equations.system z ![χ,r,0] i = 0 := congrFun hf i
  simpa only [Formula.eval, Equations.residual_eval, h, mul_zero, sub_zero] using hh

end Bellman.RightPilot.Arc24.Centered
