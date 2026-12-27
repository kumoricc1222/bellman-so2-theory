import Bellman.RightPilot.Arc24.Left.Root
import Bellman.RightPilot.Arc24.Event

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Left
open Arc25 GridInterval

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable section

def arg (z : ℝ) : Fin 4 → ℝ := ![z,selected z 0,selected z 1,0]
def input (z : ℝ) : Vec := ![z,selected z 0,selected z 1]

def run (f : Formula) : Option (SlopeBox (Fin 3)) :=
  f.run ![SlopeBox.var 0 cell.Z, SlopeBox.var 1 cell.P,
    SlopeBox.var 2 cell.Q, SlopeBox.const (point 0)]

theorem run_sound {f : Formula} {t : SlopeBox (Fin 3)} (ht : run f = some t)
    {w z : ℝ} (hw : w ∈ interval) (hz : z ∈ interval) :
    t.Encloses (input w) (input z) (f.eval (arg w)) (f.eval (arg z)) := by
  have h (i : Fin 4) :
      ((![SlopeBox.var 0 cell.Z, SlopeBox.var 1 cell.P, SlopeBox.var 2 cell.Q,
        SlopeBox.const (point 0)] : Fin 4 → SlopeBox (Fin 3)) i).Encloses
        (input w) (input z) (arg w i) (arg z i) := by
    have a := Cell.domain_iff.mp (spec hw).1
    have b := Cell.domain_iff.mp (spec hz).1
    fin_cases i
    · exact SlopeBox.var_sound 0 cell.Z (parameter.mpr hw) (parameter.mpr hz)
    · exact SlopeBox.var_sound 1 cell.P (a 0) (b 0)
    · exact SlopeBox.var_sound 2 cell.Q (a 1) (b 1)
    · exact SlopeBox.const_sound _ (by simpa [arg] using point_sound 0)
  exact Formula.sound h ht

def positive (f : Formula) : Bool := (run f).any fun t => decide (0 < t.val.lo)

theorem positive_sound {f : Formula} (hc : positive f = true)
    {z : ℝ} (hz : z ∈ interval) : 0 < f.eval (arg z) := by
  unfold positive at hc
  cases ht : run f with
  | none => simp [ht] at hc
  | some t =>
    have hp : 0 < t.val.lo := by simpa [ht] using hc
    exact (div_pos (by exact_mod_cast hp) grid_positive).trans_le
      (contains_iff.mp (run_sound ht hz hz).1).1

private theorem residual_zero {z : ℝ} (hz : z ∈ interval) (i : Fin 3) :
    (Equations.residual i).eval (arg z) = 0 := by
  rw [arg, Equations.residual_eval]
  exact congrFun ((Equations.system_zero_iff _ _ _ _).mpr
    ⟨(forces hz).1,(forces hz).2.1,rfl⟩) i

def decreasing (f : Formula) : Option Bool := do
  let a ← run (Equations.residual 0)
  let b ← run (Equations.residual 1)
  let c ← run f
  return decide (0 < (Band.minor a.slope b.slope 1 2).lo ∧
    (Band.triple a.slope b.slope c.slope).hi < 0)

open private eliminate from Bellman.RightPilot.Arc24.Secants in
theorem decreasing_sound {f : Formula} (hc : decreasing f = some true) :
    StrictAntiOn (fun z => f.eval (arg z)) interval := by
  intro z hz w hw h
  simp only [decreasing, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    decide_eq_true_eq] at hc
  obtain ⟨a,ha,b,hb,c,hc,hpos,hneg⟩ := hc
  obtain ⟨d,hd,hd'⟩ := (run_sound ha hw hz).2.2
  obtain ⟨e,he,he'⟩ := (run_sound hb hw hz).2.2
  obtain ⟨g,hg,hg'⟩ := (run_sound hc hw hz).2.2
  have hm (i j : Fin 3) :
      (Band.minor a.slope b.slope i j).Contains (d i * e j - d j * e i) :=
    sub_sound (mul_sound (hd' i) (he' j)) (mul_sound (hd' j) (he' i))
  have ht := add_sound (add_sound (mul_sound (hm 1 2) (hg' 0))
    (mul_sound (hm 2 0) (hg' 1))) (mul_sound (hm 0 1) (hg' 2))
  have hdet := (div_pos (by exact_mod_cast hpos :
    (0:ℝ) < ((Band.minor a.slope b.slope 1 2).lo : ℝ)) grid_positive).trans_le
      (contains_iff.mp (hm 1 2)).1
  have htri := (contains_iff.mp ht).2.trans_lt
    (div_neg_of_neg_of_pos (by exact_mod_cast hneg :
      ((Band.triple a.slope b.slope c.slope).hi : ℝ) < 0) grid_positive)
  simp only [residual_zero hw, residual_zero hz] at hd he
  simp only [Secant, Fin.sum_univ_three, input, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, sub_zero] at hd he hg
  exact sub_neg.mp (eliminate hd he hg hdet htri (sub_pos.mpr h))

theorem num_check : decreasing Length.numerator = some true := by decide +kernel
theorem den_check : positive Length.denominator = true := by decide +kernel
theorem det_check : positive Length.delta = true := by decide +kernel

def numerator (z : ℝ) := Length.num z (selected z 0) (selected z 1)
def denominator (z : ℝ) := Length.den z (selected z 0) (selected z 1)
def signedLength (z : ℝ) := Length.value z (selected z 0) (selected z 1)

theorem num_decreases : StrictAntiOn numerator interval := by
  simpa only [arg, Length.numerator_eval, numerator] using decreasing_sound num_check

theorem den_pos {z : ℝ} (hz : z ∈ interval) : 0 < denominator z := by
  simpa only [arg, Length.denominator_eval, denominator] using positive_sound den_check hz

theorem det_pos {z : ℝ} (hz : z ∈ interval) :
    0 < Length.det z (selected z 0) (selected z 1) := by
  simpa only [arg, Length.delta_eval] using positive_sound det_check hz

theorem length_eq (z : ℝ) : signedLength z = numerator z / denominator z :=
  (div_eq_mul_inv _ _).symm

theorem length_pos {z : ℝ} (hz : z ∈ interval) : 0 < signedLength z := by
  have hj : (21/100:ℝ) ∈ Band.interval := ⟨le_rfl,by norm_num⟩
  have hp : 0 < Band.signedLength (21/100) := (Band.length_sign hj).1.mpr
    (lt_trans (by norm_num : (21/100:ℝ) < 213/1000) Continue25.Contact.threshold_spec.1.1)
  rw [Band.length_eq] at hp
  have hn : 0 < Band.numerator (21/100) :=
    (div_pos_iff.mp hp).resolve_right (fun h => (not_lt_of_ge (Band.den_pos hj).le) h.2) |>.1
  have hn' : 0 < numerator (21/100) := by
    simpa only [numerator, Band.numerator, at_junction] using hn
  have hle : z ≤ (21/100:ℝ) := hz.2
  have hp' : 0 < numerator z := by
    rcases hle.eq_or_lt with he|hl
    · simpa only [he] using hn'
    · exact hn'.trans (num_decreases hz ⟨by norm_num,le_rfl⟩ hl)
  rw [length_eq]
  exact div_pos hp' (den_pos hz)

end
end Bellman.RightPilot.Arc24.Left
