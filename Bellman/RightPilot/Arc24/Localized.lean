import Bellman.RightPilot.Arc24.Signs

open Set Bellman.SO2
namespace Bellman.RightPilot.Arc24.Band
open Arc25 GridInterval

/-- A smaller closed box supplies the same pair by uniqueness in the
parent box. This works also when the parameter interval is a singleton. -/
def nested (c : Cell) : Bool := decide
  (cell.P.lo ≤ c.P.lo ∧ c.P.hi ≤ cell.P.hi ∧ cell.Q.lo ≤ c.Q.lo ∧ c.Q.hi ≤ cell.Q.hi ∧
    cell.R.lo ≤ c.R.lo ∧ c.R.hi ≤ cell.R.hi)

theorem localized {c : Cell} {Q : Cell.Preconditioner}
    (hc : Box.check Equations.residual c Q = some true) (hn : nested c = true)
    {z : ℝ} (hz : z ∈ interval) (ht : c.Z.Contains z) :
    selected z ∈ c.domain := by
  obtain ⟨x,⟨hx,he⟩,_⟩ := Box.unique hc ht
  have sub {A B : GridInterval} (hl : B.lo ≤ A.lo) (hr : A.hi ≤ B.hi)
      {t : ℝ} (hm : A.Contains t) : B.Contains t := by
    rw [contains_iff] at hm ⊢
    exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hl) grid_positive.le).trans hm.1,
      hm.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hr) grid_positive.le)⟩
  simp only [nested,decide_eq_true_eq] at hn
  obtain ⟨a,b,d,e,g,k⟩ := hn
  have hm := (Cell.domain_coords ht).mp hx
  have hparent := (Cell.domain_coords (x := x) (parameter.mpr hz)).mpr
    ⟨parameter.mpr hz,sub a b hm.2.1,sub d e hm.2.2.1,sub g k hm.2.2.2⟩
  rw [(unique hz).unique (spec hz) ⟨hparent,he⟩]
  exact hx

def encloses (c : Cell) (f : Formula) : Option GridInterval := do
  let t ← f.run (![SlopeBox.const c.Z, SlopeBox.const c.P, SlopeBox.const c.Q,
    SlopeBox.const c.R] : Fin 4 → SlopeBox (Fin 1))
  return t.val

theorem encloses_sound {c : Cell} {f : Formula} {J : GridInterval}
    (he : encloses c f = some J) {z : ℝ} (hz : z ∈ interval)
    (ht : c.Z.Contains z) (hx : selected z ∈ c.domain) :
    J.Contains (f.eval (arg z)) := by
  simp only [encloses,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at he
  obtain ⟨t,ht',rfl⟩ := he
  have h (i : Fin 4) :
      ((![SlopeBox.const c.Z,SlopeBox.const c.P,SlopeBox.const c.Q,SlopeBox.const c.R] :
        Fin 4 → SlopeBox (Fin 1)) i).Encloses 0 0 (arg z i) (arg z i) := by
    have hm := (Cell.domain_coords ht).mp hx
    fin_cases i
    · exact SlopeBox.const_sound _ ht
    · exact SlopeBox.const_sound _ hm.2.1
    · exact SlopeBox.const_sound _ hm.2.2.1
    · exact SlopeBox.const_sound _ (show c.R.Contains 0 from (forces hz).2.2 ▸ hm.2.2.2)
  exact (Formula.sound h ht').1

def posOn (c : Cell) (f : Formula) : Bool :=
  (encloses c f).any (fun J => decide (0 < J.lo))

theorem posOn_sound {c : Cell} {f : Formula} (he : posOn c f = true)
    {z : ℝ} (hz : z ∈ interval) (ht : c.Z.Contains z) (hx : selected z ∈ c.domain) :
    0 < f.eval (arg z) := by
  unfold posOn at he
  cases h : encloses c f with
  | none => simp [h] at he
  | some J =>
    have hp : 0 < J.lo := by simpa [h] using he
    exact (div_pos (by exact_mod_cast hp) grid_positive).trans_le
      (contains_iff.mp (encloses_sound h hz ht hx)).1

end Bellman.RightPilot.Arc24.Band
