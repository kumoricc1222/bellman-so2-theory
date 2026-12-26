import Bellman.RightPilot.Arc25.Seams
import Bellman.RightPilot.Arc25.Roots15
import Bellman.RightPilot.Arc25.Data30

namespace Bellman.RightPilot.Arc25.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

theorem seam15 : cell15.Ordered cell16 :=
  Cell.ordered_of_check (Q := pre15) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam16 : cell16.Ordered cell17 :=
  Cell.ordered_of_check (Q := pre16) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam17 : cell17.Ordered cell18 :=
  Cell.ordered_of_check (Q := pre17) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam18 : cell18.Ordered cell19 :=
  Cell.ordered_of_check (Q := pre18) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam19 : cell19.Ordered cell20 :=
  Cell.ordered_of_check (Q := pre19) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam20 : cell20.Ordered cell21 :=
  Cell.ordered_of_check (Q := pre20) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam21 : cell21.Ordered cell22 :=
  Cell.ordered_of_check (Q := pre21) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam22 : cell22.Ordered cell23 :=
  Cell.ordered_of_check (Q := pre22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam23 : cell23.Ordered cell24 :=
  Cell.ordered_of_check (Q := pre23) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam24 : cell24.Ordered cell25 :=
  Cell.ordered_of_check (Q := pre24) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam25 : cell25.Ordered cell26 :=
  Cell.ordered_of_check (Q := pre25) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam26 : cell26.Ordered cell27 :=
  Cell.ordered_of_check (Q := pre26) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam27 : cell27.Ordered cell28 :=
  Cell.ordered_of_check (Q := pre27) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam28 : cell28.Ordered cell29 :=
  Cell.ordered_of_check (Q := pre28) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam29 : cell29.Ordered cell30 :=
  Cell.ordered_of_check (Q := pre29) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Bellman.RightPilot.Arc25.Atlas
