import Bellman.RightPilot.Arc25.Seams
import Bellman.RightPilot.Arc25.Roots105
import Bellman.RightPilot.Arc25.Data120

namespace Bellman.RightPilot.Arc25.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

theorem seam105 : cell105.Ordered cell106 :=
  Cell.ordered_of_check (Q := pre105) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam106 : cell106.Ordered cell107 :=
  Cell.ordered_of_check (Q := pre106) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam107 : cell107.Ordered cell108 :=
  Cell.ordered_of_check (Q := pre107) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam108 : cell108.Ordered cell109 :=
  Cell.ordered_of_check (Q := pre108) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam109 : cell109.Ordered cell110 :=
  Cell.ordered_of_check (Q := pre109) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam110 : cell110.Ordered cell111 :=
  Cell.ordered_of_check (Q := pre110) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam111 : cell111.Ordered cell112 :=
  Cell.ordered_of_check (Q := pre111) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam112 : cell112.Ordered cell113 :=
  Cell.ordered_of_check (Q := pre112) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam113 : cell113.Ordered cell114 :=
  Cell.ordered_of_check (Q := pre113) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam114 : cell114.Ordered cell115 :=
  Cell.ordered_of_check (Q := pre114) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam115 : cell115.Ordered cell116 :=
  Cell.ordered_of_check (Q := pre115) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam116 : cell116.Ordered cell117 :=
  Cell.ordered_of_check (Q := pre116) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam117 : cell117.Ordered cell118 :=
  Cell.ordered_of_check (Q := pre117) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam118 : cell118.Ordered cell119 :=
  Cell.ordered_of_check (Q := pre118) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam119 : cell119.Ordered cell120 :=
  Cell.ordered_of_check (Q := pre119) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Bellman.RightPilot.Arc25.Atlas
