import Bellman.SO2.CisInterval

/-! Small expression language for the three residuals. Indices
0, 1, 2, 3 denote the real parameter and the three unknowns. -/
namespace Bellman.RightPilot.Arc25

inductive Formula where
  | lit (q : ℚ)
  | coord (j : Fin 4)
  | add (a b : Formula)
  | sub (a b : Formula)
  | neg (a : Formula)
  | mul (a b : Formula)
  | inv (a : Formula)
  | sqrt (a : Formula)
  | sin (a : Formula)
  | cos (a : Formula)

noncomputable def Formula.eval (v : Fin 4 → ℝ) : Formula → ℝ
  | .lit q => q
  | .coord j => v j
  | .add a b => a.eval v + b.eval v
  | .sub a b => a.eval v - b.eval v
  | .neg a => -a.eval v
  | .mul a b => a.eval v * b.eval v
  | .inv a => (a.eval v)⁻¹
  | .sqrt a => Real.sqrt (a.eval v)
  | .sin a => Real.sin (a.eval v)
  | .cos a => Real.cos (a.eval v)

end Bellman.RightPilot.Arc25
