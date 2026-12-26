import Bellman.RightPilot.Arc25.Seams
import Bellman.RightPilot.Arc25.Roots90
import Bellman.RightPilot.Arc25.Data105

namespace Bellman.RightPilot.Arc25.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

theorem seam90 : cell90.Ordered cell91 :=
  Cell.ordered_of_check (Q := pre90) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam91 : cell91.Ordered cell92 :=
  Cell.ordered_of_check (Q := pre91) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam92 : cell92.Ordered cell93 :=
  Cell.ordered_of_check (Q := pre92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam93 : cell93.Ordered cell94 :=
  Cell.ordered_of_check (Q := pre93) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam94 : cell94.Ordered cell95 :=
  Cell.ordered_of_check (Q := pre94) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam95 : cell95.Ordered cell96 :=
  Cell.ordered_of_check (Q := pre95) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam96 : cell96.Ordered cell97 :=
  Cell.ordered_of_check (Q := pre96) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam97 : cell97.Ordered cell98 :=
  Cell.ordered_of_check (Q := pre97) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam98 : cell98.Ordered cell99 :=
  Cell.ordered_of_check (Q := pre98) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam99 : cell99.Ordered cell100 :=
  Cell.ordered_of_check (Q := pre99) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam100 : cell100.Ordered cell101 :=
  Cell.ordered_of_check (Q := pre100) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam101 : cell101.Ordered cell102 :=
  Cell.ordered_of_check (Q := pre101) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam102 : cell102.Ordered cell103 :=
  Cell.ordered_of_check (Q := pre102) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam103 : cell103.Ordered cell104 :=
  Cell.ordered_of_check (Q := pre103) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam104 : cell104.Ordered cell105 :=
  Cell.ordered_of_check (Q := pre104) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Bellman.RightPilot.Arc25.Atlas
