import Bellman.RightPilot.Arc25.Atlas
import Bellman.RightPilot.Arc25.RootCheck

namespace Bellman.RightPilot.Arc25.Atlas

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

private def hasRun (c : Cell) : Bool :=
  decide c.admissible && (Cell.collect (runXYZ c.Z c.sides)).isSome

private theorem hasRun_all : cells.all hasRun = true := by decide +kernel

theorem checked_runs : ∀ c ∈ cells, c.admissible ∧
    ∃ T : Fin 3 → SlopeBox (Fin 3), ∀ i, runXYZ c.Z c.sides i = some (T i) := by
  intro c hc
  have h := List.all_eq_true.mp hasRun_all c hc
  simp only [hasRun, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
  obtain ⟨ha,T,hT⟩ := h
  exact ⟨ha,T,Cell.collect_spec hT⟩

end Bellman.RightPilot.Arc25.Atlas
