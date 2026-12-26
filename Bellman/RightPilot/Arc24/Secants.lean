import Bellman.RightPilot.Arc24.Branch

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Band
open Arc25 GridInterval

/-- All three varying coordinates move at once. The fourth coordinate is
fixed at zero by the third equation. -/
def run (f : Formula) : Option (SlopeBox (Fin 3)) :=
  f.run ![SlopeBox.var 0 cell.Z, SlopeBox.var 1 cell.P,
    SlopeBox.var 2 cell.Q, SlopeBox.const (point 0)]

noncomputable def arg (z : ℝ) : Fin 4 → ℝ := ![z,selected z 0,selected z 1,0]
noncomputable def input (z : ℝ) : Vec := ![z,selected z 0,selected z 1]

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

def minor (a b : Fin 3 → GridInterval) (i j : Fin 3) : GridInterval :=
  ((a i).mul (b j)).sub ((a j).mul (b i))

def triple (a b c : Fin 3 → GridInterval) : GridInterval :=
  (((minor a b 1 2).mul (c 0)).add ((minor a b 2 0).mul (c 1))).add
    ((minor a b 0 1).mul (c 2))

def decreasing (f : Formula) : Option Bool := do
  let a ← run (Equations.residual 0)
  let b ← run (Equations.residual 1)
  let c ← run f
  return decide (0 < (minor a.slope b.slope 1 2).lo ∧
    (triple a.slope b.slope c.slope).hi < 0)

private theorem residual_zero {z : ℝ} (hz : z ∈ interval) (i : Fin 3) :
    (Equations.residual i).eval (arg z) = 0 := by
  rw [arg, Equations.residual_eval]
  exact congrFun ((Equations.system_zero_iff _ _ _ _).mpr
    ⟨(forces hz).1,(forces hz).2.1,rfl⟩) i

private theorem eliminate {A B C D E F G H J dz dx dy dn : ℝ}
    (hf : 0 = A * dz + B * dx + C * dy)
    (hg : 0 = D * dz + E * dx + F * dy)
    (hn : dn = G * dz + H * dx + J * dy)
    (hdet : 0 < B*F-C*E)
    (htri : (B*F-C*E)*G + (C*D-A*F)*H + (A*E-B*D)*J < 0)
    (hz : 0 < dz) : dn < 0 := by
  have he : (B*F-C*E)*dn =
      ((B*F-C*E)*G + (C*D-A*F)*H + (A*E-B*D)*J)*dz := by
    linear_combination (B*F-C*E)*hn + (J*E-H*F)*hf + (H*C-J*B)*hg
  exact neg_of_mul_neg_right (he.trans_lt (mul_neg_of_neg_of_pos htri hz)) hdet.le

/-- A two-point Cramer identity proves a strict comparison without
assuming that the selected branch is differentiable. -/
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
      (minor a.slope b.slope i j).Contains (d i * e j - d j * e i) :=
    sub_sound (mul_sound (hd' i) (he' j)) (mul_sound (hd' j) (he' i))
  have ht := add_sound (add_sound (mul_sound (hm 1 2) (hg' 0))
    (mul_sound (hm 2 0) (hg' 1))) (mul_sound (hm 0 1) (hg' 2))
  have hdet := (div_pos (by exact_mod_cast hpos :
    (0:ℝ) < ((minor a.slope b.slope 1 2).lo : ℝ)) grid_positive).trans_le
      (contains_iff.mp (hm 1 2)).1
  have htri := (contains_iff.mp ht).2.trans_lt
    (div_neg_of_neg_of_pos (by exact_mod_cast hneg :
      ((triple a.slope b.slope c.slope).hi : ℝ) < 0) grid_positive)
  simp only [residual_zero hw, residual_zero hz] at hd he
  simp only [Secant, Fin.sum_univ_three, input, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, sub_zero] at hd he hg
  exact sub_neg.mp (eliminate hd he hg hdet htri (sub_pos.mpr h))

end Bellman.RightPilot.Arc24.Band
