import Bellman.RightPilot.Arc25.Evaluator
import Bellman.RightPilot.Arc25.Residual
import Bellman.RightPilot.Arc25.RootCriterion

open Bellman.SO2
namespace Bellman.RightPilot.Arc25

def runXYZ (Z : GridInterval) (B : Fin 3 → GridInterval) (i : Fin 3) :
    Option (SlopeBox (Fin 3)) :=
  (residual i).run ![SlopeBox.const Z, SlopeBox.var 0 (B 0),
    SlopeBox.var 1 (B 1), SlopeBox.var 2 (B 2)]

def runZ (Z : GridInterval) (B : Fin 3 → GridInterval) (i : Fin 3) :
    Option (SlopeBox (Fin 1)) :=
  (residual i).run ![SlopeBox.var 0 Z, SlopeBox.const (B 0),
    SlopeBox.const (B 1), SlopeBox.const (B 2)]

private theorem xyz_encloses {Z : GridInterval} {B : Fin 3 → GridInterval}
    {T : Fin 3 → SlopeBox (Fin 3)} (ht : ∀ i, runXYZ Z B i = some (T i))
    {z : ℝ} (hz : Z.Contains z) {x y : Vec}
    (hx : ∀ j, (B j).Contains (x j)) (hy : ∀ j, (B j).Contains (y j)) (i : Fin 3) :
    (T i).Encloses x y (system z x i) (system z y i) := by
  have hw : ∀ j : Fin 4,
      (![SlopeBox.const Z, SlopeBox.var 0 (B 0), SlopeBox.var 1 (B 1),
        SlopeBox.var 2 (B 2)] : Fin 4 → SlopeBox (Fin 3)) j |>.Encloses
        x y (![z,x 0,x 1,x 2] j) (![z,y 0,y 1,y 2] j) := by
    intro j
    fin_cases j
    · exact SlopeBox.const_sound Z hz
    · exact SlopeBox.var_sound 0 (B 0) (hx 0) (hy 0)
    · exact SlopeBox.var_sound 1 (B 1) (hx 1) (hy 1)
    · exact SlopeBox.var_sound 2 (B 2) (hx 2) (hy 2)
  have h := Formula.sound hw (show (residual i).run _ = some (T i) from ht i)
  simpa only [residual_eval, system] using h

theorem runXYZ_sound {Z : GridInterval} {B : Fin 3 → GridInterval}
    {T : Fin 3 → SlopeBox (Fin 3)} (ht : ∀ i, runXYZ Z B i = some (T i))
    {z : ℝ} (hz : Z.Contains z) {x y : Vec}
    (hx : ∀ j, (B j).Contains (x j)) (hy : ∀ j, (B j).Contains (y j)) :
    ∃ L : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i, Secant x y (L i) (system z x i) (system z y i)) ∧
      ∀ i j, ((T i).slope j).Contains (L i j) := by
  classical
  have h (i : Fin 3) := (xyz_encloses ht hz hx hy i).2.2
  choose d hd hD using h
  exact ⟨d,hd,hD⟩

private theorem z_encloses {Z : GridInterval} {B : Fin 3 → GridInterval}
    {T : Fin 3 → SlopeBox (Fin 1)} (ht : ∀ i, runZ Z B i = some (T i))
    {z z₀ : ℝ} (hz : Z.Contains z) (hz₀ : Z.Contains z₀)
    {c : Vec} (hc : ∀ j, (B j).Contains (c j)) (i : Fin 3) :
    (T i).Encloses ![z] ![z₀] (system z c i) (system z₀ c i) := by
  have hw : ∀ j : Fin 4,
      (![SlopeBox.var 0 Z, SlopeBox.const (B 0), SlopeBox.const (B 1),
        SlopeBox.const (B 2)] : Fin 4 → SlopeBox (Fin 1)) j |>.Encloses
        ![z] ![z₀] (![z,c 0,c 1,c 2] j) (![z₀,c 0,c 1,c 2] j) := by
    intro j
    fin_cases j
    · exact SlopeBox.var_sound 0 Z hz hz₀
    · exact SlopeBox.const_sound _ (hc 0)
    · exact SlopeBox.const_sound _ (hc 1)
    · exact SlopeBox.const_sound _ (hc 2)
  have h := Formula.sound hw (show (residual i).run _ = some (T i) from ht i)
  simpa only [residual_eval, system] using h

theorem runZ_sound {Z : GridInterval} {B : Fin 3 → GridInterval}
    {T : Fin 3 → SlopeBox (Fin 1)} (ht : ∀ i, runZ Z B i = some (T i))
    {z z₀ : ℝ} (hz : Z.Contains z) (hz₀ : Z.Contains z₀)
    {c : Vec} (hc : ∀ j, (B j).Contains (c j)) :
    ∃ d : Vec, ∀ i, system z c i - system z₀ c i = d i * (z-z₀) ∧
      ((T i).slope 0).Contains (d i) := by
  classical
  have h (i : Fin 3) := (z_encloses ht hz hz₀ hc i).2.2
  choose d hd hD using h
  refine ⟨fun i => d i 0, fun i => ⟨?_,hD i 0⟩⟩
  simpa only [Secant, Fin.sum_univ_one, Matrix.cons_val_zero] using hd i

theorem runZ_center {Z : GridInterval} {B : Fin 3 → GridInterval}
    {T : Fin 3 → SlopeBox (Fin 1)} (ht : ∀ i, runZ Z B i = some (T i))
    {z : ℝ} (hz : Z.Contains z) {c : Vec} (hc : ∀ j, (B j).Contains (c j)) :
    ∀ i, (T i).val.Contains (system z c i) :=
  fun i => (z_encloses ht hz hz hc i).1

end Bellman.RightPilot.Arc25
