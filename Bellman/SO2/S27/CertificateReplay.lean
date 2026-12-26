import Lean.Elab.Tactic

namespace Bellman.SO2.S27

/-- The default asks the kernel to reduce each closed certificate. Setting this
option to false chooses Lean's compiler-backed reduction of the same term. -/
register_option bellman.kernelReplay : Bool := {
  defValue := true
  descr := "reduce closed S27 arithmetic certificates in the kernel"
}

open Lean Elab Tactic in
elab "s27_certificate" : tactic => do
  if bellman.kernelReplay.get (← getOptions) then
    evalTactic (← `(tactic| decide +kernel))
  else
    evalTactic (← `(tactic| native_decide))

end Bellman.SO2.S27
