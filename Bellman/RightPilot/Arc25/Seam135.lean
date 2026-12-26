import Bellman.RightPilot.Arc25.Seams
import Bellman.RightPilot.Arc25.Roots135

namespace Bellman.RightPilot.Arc25.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

theorem seam135 : cell135.Ordered cell136 :=
  Cell.ordered_of_check (Q := pre135) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam136 : cell136.Ordered cell137 :=
  Cell.ordered_of_check (Q := pre136) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam137 : cell137.Ordered cell138 :=
  Cell.ordered_of_check (Q := pre137) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam138 : cell138.Ordered cell139 :=
  Cell.ordered_of_check (Q := pre138) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam139 : cell139.Ordered cell140 :=
  Cell.ordered_of_check (Q := pre139) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Bellman.RightPilot.Arc25.Atlas
