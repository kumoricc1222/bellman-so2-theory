import Bellman.RightPilot.Arc24.Tail.Window
import Bellman.RightPilot.Arc24.Tail.Atoms

namespace Bellman.RightPilot.Arc24.Tail
open Arc25

noncomputable def loads (z : ℝ) (k : ℕ) :=
  windowLoad (atoms z) (starts z) (ends z) (fun _ => windowForce z) k

end Bellman.RightPilot.Arc24.Tail
