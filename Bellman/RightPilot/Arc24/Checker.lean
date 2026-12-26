import Bellman.RightPilot.Arc24.Equations
import Bellman.RightPilot.Arc25.RootCheck

open Bellman.SO2
namespace Bellman.RightPilot.Arc24.Box
open Arc25

/-- Three-dimensional secant calculation for a family of residuals
with one external parameter. S24 uses an auxiliary equation e = 0. -/
abbrev Family := Fin 3 → Formula

noncomputable def eval (f : Family) (z : ℝ) (x : Vec) : Vec :=
  fun i => (f i).eval ![z,x 0,x 1,x 2]

def inCoordinates (f : Family) (c : Cell) (i : Fin 3) : Option (SlopeBox (Fin 3)) :=
  (f i).run ![SlopeBox.const c.Z, SlopeBox.var 0 c.P, SlopeBox.var 1 c.Q, SlopeBox.var 2 c.R]

def inParameter (f : Family) (c : Cell) (Z : GridInterval) (i : Fin 3) : Option (SlopeBox (Fin 1)) :=
  (f i).run ![SlopeBox.var 0 Z, SlopeBox.const (c.centerBoxes 0),
    SlopeBox.const (c.centerBoxes 1), SlopeBox.const (c.centerBoxes 2)]

def check (f : Family) (c : Cell) (Q : Cell.Preconditioner) : Option Bool := do
  let T ← Cell.collect (inCoordinates f c)
  let U ← Cell.collect (inParameter f c c.Z)
  let V ← Cell.collect (inParameter f c (GridInterval.point (Cell.mid c.Z)))
  return decide ((∀ i, 0 ≤ c.radii i) ∧ 0 ≤ Cell.rad c.Z) &&
    RowBounds.rowsOK Q (fun i j => (T i).slope j)
      (fun i => (U i).slope 0) (fun i => (V i).val) c.radii (Cell.rad c.Z)

private theorem coords {f : Family} {c : Cell}
    {T : Fin 3 → SlopeBox (Fin 3)} (ht : Cell.collect (inCoordinates f c) = some T)
    {z : ℝ} (hz : c.Z.Contains z) {x y : Vec}
    (hx : x ∈ c.domain) (hy : y ∈ c.domain) (i : Fin 3) :
    (T i).Encloses x y (eval f z x i) (eval f z y i) := by
  have h : ∀ j : Fin 4, ((![SlopeBox.const c.Z, SlopeBox.var 0 c.P,
      SlopeBox.var 1 c.Q, SlopeBox.var 2 c.R] : Fin 4 → SlopeBox (Fin 3)) j).Encloses
        x y (![z,x 0,x 1,x 2] j) (![z,y 0,y 1,y 2] j) := by
    intro j
    have a := Cell.domain_iff.mp hx
    have b := Cell.domain_iff.mp hy
    fin_cases j
    · exact SlopeBox.const_sound c.Z hz
    · exact SlopeBox.var_sound 0 c.P (a 0) (b 0)
    · exact SlopeBox.var_sound 1 c.Q (a 1) (b 1)
    · exact SlopeBox.var_sound 2 c.R (a 2) (b 2)
  exact Formula.sound h (show (f i).run _ = some (T i) from Cell.collect_spec ht i)

private theorem param {f : Family} {c : Cell} {Z : GridInterval}
    {T : Fin 3 → SlopeBox (Fin 1)} (ht : Cell.collect (inParameter f c Z) = some T)
    {z w : ℝ} (hz : Z.Contains z) (hw : Z.Contains w) (i : Fin 3) :
    (T i).Encloses ![z] ![w] (eval f z c.center i) (eval f w c.center i) := by
  have h : ∀ j : Fin 4, ((![SlopeBox.var 0 Z, SlopeBox.const (c.centerBoxes 0),
        SlopeBox.const (c.centerBoxes 1), SlopeBox.const (c.centerBoxes 2)] :
          Fin 4 → SlopeBox (Fin 1)) j).Encloses ![z] ![w]
      (![z,c.center 0,c.center 1,c.center 2] j) (![w,c.center 0,c.center 1,c.center 2] j) := by
    intro j
    fin_cases j
    · exact SlopeBox.var_sound 0 Z hz hw
    · exact SlopeBox.const_sound _ (c.center_mem 0)
    · exact SlopeBox.const_sound _ (c.center_mem 1)
    · exact SlopeBox.const_sound _ (c.center_mem 2)
  exact Formula.sound h (show (f i).run _ = some (T i) from Cell.collect_spec ht i)

theorem sound {f : Family} {c : Cell} {Q : Cell.Preconditioner}
    (hc : check f c Q = some true) {z : ℝ} (hz : c.Z.Contains z) :
    ∃! x : Vec, x ∈ c.domain ∧ eval f z x = 0 := by
  simp only [check, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨T,hT,U,hU,V,hV,⟨hr,hz0⟩,hrows⟩ := hc
  have hm : c.Z.Contains (Cell.mid c.Z : ℝ) := by
    rw [Cell.mid_rad,sub_self,abs_zero]
    exact_mod_cast hz0
  refine RowBounds.rows_root (eval f) {t | c.Z.Contains t} (Cell.mid c.Z) c.center Q
    (fun i j => (T i).slope j) (fun i => (U i).slope 0) (fun i => (V i).val)
    c.radii (Cell.rad c.Z) hr hz0 hrows ?_ ?_ ?_ (fun _ ht => Cell.mid_rad.mp ht) z hz
  · intro t ht x hx y hy
    choose d hd he using fun i => (coords hT ht hx hy i).2.2
    exact ⟨d,hd,he⟩
  · intro t ht
    choose d hd he using fun i => (param hU ht hm i).2.2
    refine ⟨fun i => d i 0,?_,fun i => he i 0⟩
    intro i
    simpa only [Secant,Fin.sum_univ_one,Matrix.cons_val_zero] using hd i
  · intro i
    exact (param hV (GridInterval.point_sound _) (GridInterval.point_sound _) i).1

theorem unique {c : Cell} {Q : Cell.Preconditioner}
    (hc : check Equations.residual c Q = some true) {z : ℝ} (hz : c.Z.Contains z) :
    ∃! x : Vec, x ∈ c.domain ∧ Equations.system z x = 0 := by
  have he : eval Equations.residual z = Equations.system z := by
    funext x i
    exact Equations.residual_eval z (x 0) (x 1) (x 2) i
  rw [← he]
  exact sound hc hz

end Bellman.RightPilot.Arc24.Box
