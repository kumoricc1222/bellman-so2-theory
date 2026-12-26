import Bellman.RightPilot.Arc25.Comparison
import Bellman.RightPilot.Arc25.Domain
import Bellman.RightPilot.Arc25.Data135

open Bellman.SO2 GridInterval
namespace Bellman.RightPilot.Arc25.Comparison

def sine : Formula :=
  let z := Formula.coord 0
  let r := Formula.coord 3
  let a := Formula.sqrt (.sub (.lit 1) z)
  let b := Formula.sqrt z
  let cr := Formula.cos r
  let h := Formula.sqrt (.sub (.lit 1) (.mul z (.mul cr cr)))
  .sub (.mul b h) (.mul (.mul a b) cr)

theorem sine_eval (z p q r : ℝ) :
    sine.eval ![z,p,q,r] = sinEnd z r := by
  simp [sine,Formula.eval,sinEnd,height,legA,legB,pow_two]

def vars (c : Cell) : Fin 4 → GridInterval := ![c.Z,c.P,c.Q,c.R]

def symmBox (t : ℚ) : GridInterval :=
  ⟨-(point t).hi,(point t).hi⟩

theorem symmBox_mem {t : ℚ} {x : ℝ} (h : |x| ≤ (t:ℝ)) : (symmBox t).Contains x := by
  have hh := (contains_iff.mp (point_sound t)).2
  rw [contains_iff]
  simp only [symmBox,Int.cast_neg,neg_div]
  exact abs_le.mp (h.trans hh)

def slopeRange (t : SlopeBox (Fin 4)) : GridInterval :=
  (((t.slope 0).add ((t.slope 1).mul (symmBox 1))).add
    ((t.slope 2).mul (symmBox 2))).add ((t.slope 3).mul (symmBox (17/5)))

def speed (c : Cell) (f : Formula) : Option GridInterval := do
  let t ← f.run (fun i => SlopeBox.var i (vars c i))
  return slopeRange t

private theorem vars_mem {c : Cell} {z : ℝ} {x : Vec}
    (h : c.Contains z (x 0) (x 1) (x 2)) :
    ∀ i, (vars c i).Contains (![z,x 0,x 1,x 2] i) := by
  intro i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem speed_sound {c : Cell} {z w : ℝ} {x y : Vec} (h : z < w)
    (hx : c.Contains z (x 0) (x 1) (x 2)) (hy : c.Contains w (y 0) (y 1) (y 2))
    (h₀ : |y 0-x 0| ≤ w-z) (h₁ : |y 1-x 1| ≤ 2*(w-z))
    (h₂ : |y 2-x 2| ≤ 17/5*(w-z)) {f : Formula} {J : GridInterval}
    (hc : speed c f = some J) :
    J.Contains ((f.eval ![w,y 0,y 1,y 2] - f.eval ![z,x 0,x 1,x 2]) / (w-z)) := by
  simp only [speed,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hc
  obtain ⟨t,ht,rfl⟩ := hc
  have hw := fun i => SlopeBox.var_sound i (vars c i) (vars_mem hy i) (vars_mem hx i)
  obtain ⟨d,hd,hD⟩ := (Formula.sound hw ht).2.2
  have hp := sub_pos.mpr h
  have aux {v : ℝ} {b : ℚ} (hv : |v| ≤ (b:ℝ)*(w-z)) :
      (symmBox b).Contains (v/(w-z)) := by
    apply symmBox_mem
    rw [abs_div, abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr hv
  have m₀ := aux (b := 1) (v := y 0-x 0) (by simpa using h₀)
  have m₁ := aux (b := 2) (v := y 1-x 1) (by simpa using h₁)
  have m₂ := aux (b := 17/5) (v := y 2-x 2) (by push_cast; exact h₂)
  have hm := add_sound (add_sound (add_sound (hD 0) (mul_sound (hD 1) m₀))
    (mul_sound (hD 2) m₁)) (mul_sound (hD 3) m₂)
  unfold Secant at hd
  rw [hd]
  have eq : (∑ i : Fin 4, d i * (![w,y 0,y 1,y 2] i - ![z,x 0,x 1,x 2] i)) / (w-z) =
      d 0 + d 1*((y 0-x 0)/(w-z)) + d 2*((y 1-x 1)/(w-z)) + d 3*((y 2-x 2)/(w-z)) := by
    simp [Fin.sum_univ_succ]
    field_simp
    ring
  rw [eq]
  exact hm

def speedCheck (c : Cell) : Option Bool := do
  let L ← speed c (estimate false)
  let S ← speed c sine
  return decide (43/100 ≤ L.rational.lo ∧ -1 ≤ S.rational.lo ∧ S.rational.hi ≤ 1)

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

theorem speed138 : speedCheck Atlas.cell138 = some true := by decide +kernel
theorem speed139 : speedCheck Atlas.cell139 = some true := by decide +kernel
theorem speed140 : speedCheck Atlas.cell140 = some true := by decide +kernel

end Bellman.RightPilot.Arc25.Comparison
