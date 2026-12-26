import Bellman.RightPilot.Arc25.Expr
import Bellman.RightPilot.Arc25.SlopeTrig

open Bellman.SO2
namespace Bellman.RightPilot.Arc25.Formula
variable {ι : Type} [Fintype ι]

/-- The same residual can be evaluated with one varying parameter or
three varying coordinates. Failed domain checks return no enclosure. -/
def run (w : Fin 4 → SlopeBox ι) : Formula → Option (SlopeBox ι)
  | .lit q => some (SlopeBox.const (GridInterval.point q))
  | .coord j => some (w j)
  | .add a b => do return (← a.run w).add (← b.run w)
  | .sub a b => do return (← a.run w).sub (← b.run w)
  | .mul a b => do return (← a.run w).mul (← b.run w)
  | .neg a => do return (← a.run w).neg
  | .inv a => do
      let b ← a.run w
      if 0 < b.val.lo then some b.inv else none
  | .sqrt a => do
      let b ← a.run w
      if b.val.sqrtCheck b.val.sqrt = true ∧ 0 < b.val.lo ∧
          0 < (b.val.sqrt.add b.val.sqrt).lo then some b.sqrt else none
  | .sin a => do
      let b ← a.run w
      if 0 ≤ b.val.lo ∧ b.val.hi ≤ GridInterval.scale then some b.sin else none
  | .cos a => do
      let b ← a.run w
      if 0 ≤ b.val.lo ∧ b.val.hi ≤ GridInterval.scale then some b.cos else none

theorem sound {w : Fin 4 → SlopeBox ι} {x y : ι → ℝ} {u v : Fin 4 → ℝ}
    (h : ∀ i, (w i).Encloses x y (u i) (v i)) {f : Formula} {b : SlopeBox ι}
    (hcheck : f.run w = some b) : b.Encloses x y (f.eval u) (f.eval v) := by
  induction f generalizing b with
  | lit q =>
    simp only [run, Option.some.injEq] at hcheck
    subst b
    exact SlopeBox.const_sound _ (GridInterval.point_sound q)
  | coord j =>
    simp only [run, Option.some.injEq] at hcheck
    subst b
    exact h j
  | add a c ia ic =>
    simp [run,Option.bind_eq_some_iff] at hcheck
    obtain ⟨A,hA,C,hC,rfl⟩ := hcheck
    exact SlopeBox.add_sound (ia hA) (ic hC)
  | sub a c ia ic =>
    simp [run,Option.bind_eq_some_iff] at hcheck
    obtain ⟨A,hA,C,hC,rfl⟩ := hcheck
    exact SlopeBox.sub_sound (ia hA) (ic hC)
  | mul a c ia ic =>
    simp [run,Option.bind_eq_some_iff] at hcheck
    obtain ⟨A,hA,C,hC,rfl⟩ := hcheck
    exact SlopeBox.mul_sound (ia hA) (ic hC)
  | neg a ia =>
    simp [run,Option.bind_eq_some_iff] at hcheck
    obtain ⟨A,hA,rfl⟩ := hcheck
    exact SlopeBox.neg_sound (ia hA)
  | inv a ia =>
    simp only [run, bind, Option.bind_eq_some_iff] at hcheck
    obtain ⟨A,hA,e⟩ := hcheck
    split at e
    · rename_i hv
      cases e
      exact SlopeBox.inv_checked (ia hA) (decide_eq_true hv)
    · contradiction
  | sqrt a ia =>
    simp only [run, bind, Option.bind_eq_some_iff] at hcheck
    obtain ⟨A,hA,e⟩ := hcheck
    split at e
    · rename_i hv
      cases e
      exact SlopeBox.sqrt_checked (ia hA) hv.1 hv.2.1 hv.2.2
    · contradiction
  | sin a ia =>
    simp only [run, bind, Option.bind_eq_some_iff] at hcheck
    obtain ⟨A,hA,e⟩ := hcheck
    split at e
    · rename_i hv
      cases e
      exact SlopeBox.sin_sound (ia hA) hv.1 hv.2
    · contradiction
  | cos a ia =>
    simp only [run, bind, Option.bind_eq_some_iff] at hcheck
    obtain ⟨A,hA,e⟩ := hcheck
    split at e
    · rename_i hv
      cases e
      exact SlopeBox.cos_sound (ia hA) hv.1 hv.2
    · contradiction

end Bellman.RightPilot.Arc25.Formula