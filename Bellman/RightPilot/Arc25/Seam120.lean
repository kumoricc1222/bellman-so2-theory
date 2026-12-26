import Bellman.RightPilot.Arc25.Seams
import Bellman.RightPilot.Arc25.Roots120
import Bellman.RightPilot.Arc25.Data135

namespace Bellman.RightPilot.Arc25.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

theorem seam120 : cell120.Ordered cell121 :=
  Cell.ordered_of_check (Q := pre120) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam121 : cell121.Ordered cell122 :=
  Cell.ordered_of_check (Q := pre121) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam122 : cell122.Ordered cell123 :=
  Cell.ordered_of_check (Q := pre122) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam123 : cell123.Ordered cell124 :=
  Cell.ordered_of_check (Q := pre123) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam124 : cell124.Ordered cell125 :=
  Cell.ordered_of_check (Q := pre124) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam125 : cell125.Ordered cell126 :=
  Cell.ordered_of_check (Q := pre125) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam126 : cell126.Ordered cell127 :=
  Cell.ordered_of_check (Q := pre126) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam127 : cell127.Ordered cell128 :=
  Cell.ordered_of_check (Q := pre127) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam128 : cell128.Ordered cell129 :=
  Cell.ordered_of_check (Q := pre128) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam129 : cell129.Ordered cell130 :=
  Cell.ordered_of_check (Q := pre129) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam130 : cell130.Ordered cell131 :=
  Cell.ordered_of_check (Q := pre130) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam131 : cell131.Ordered cell132 :=
  Cell.ordered_of_check (Q := pre131) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam132 : cell132.Ordered cell133 :=
  Cell.ordered_of_check (Q := pre132) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam133 : cell133.Ordered cell134 :=
  Cell.ordered_of_check (Q := pre133) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam134 : cell134.Ordered cell135 :=
  Cell.ordered_of_check (Q := pre134) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Bellman.RightPilot.Arc25.Atlas
