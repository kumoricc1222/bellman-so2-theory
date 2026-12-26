import Bellman.RightPilot.Arc25.Seams
import Bellman.RightPilot.Arc25.Roots0
import Bellman.RightPilot.Arc25.Data15

namespace Bellman.RightPilot.Arc25.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

theorem seam0 : cell0.Ordered cell1 :=
  Cell.ordered_of_check (Q := pre0) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam1 : cell1.Ordered cell2 :=
  Cell.ordered_of_check (Q := pre1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam2 : cell2.Ordered cell3 :=
  Cell.ordered_of_check (Q := pre2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam3 : cell3.Ordered cell4 :=
  Cell.ordered_of_check (Q := pre3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam4 : cell4.Ordered cell5 :=
  Cell.ordered_of_check (Q := pre4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam5 : cell5.Ordered cell6 :=
  Cell.ordered_of_check (Q := pre5) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam6 : cell6.Ordered cell7 :=
  Cell.ordered_of_check (Q := pre6) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam7 : cell7.Ordered cell8 :=
  Cell.ordered_of_check (Q := pre7) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam8 : cell8.Ordered cell9 :=
  Cell.ordered_of_check (Q := pre8) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam9 : cell9.Ordered cell10 :=
  Cell.ordered_of_check (Q := pre9) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam10 : cell10.Ordered cell11 :=
  Cell.ordered_of_check (Q := pre10) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam11 : cell11.Ordered cell12 :=
  Cell.ordered_of_check (Q := pre11) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam12 : cell12.Ordered cell13 :=
  Cell.ordered_of_check (Q := pre12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam13 : cell13.Ordered cell14 :=
  Cell.ordered_of_check (Q := pre13) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam14 : cell14.Ordered cell15 :=
  Cell.ordered_of_check (Q := pre14) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Bellman.RightPilot.Arc25.Atlas
