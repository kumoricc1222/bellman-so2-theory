import Bellman.RightPilot.Arc25.Seams
import Bellman.RightPilot.Arc25.Roots45
import Bellman.RightPilot.Arc25.Data60

namespace Bellman.RightPilot.Arc25.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

theorem seam45 : cell45.Ordered cell46 :=
  Cell.ordered_of_check (Q := pre45) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam46 : cell46.Ordered cell47 :=
  Cell.ordered_of_check (Q := pre46) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam47 : cell47.Ordered cell48 :=
  Cell.ordered_of_check (Q := pre47) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam48 : cell48.Ordered cell49 :=
  Cell.ordered_of_check (Q := pre48) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam49 : cell49.Ordered cell50 :=
  Cell.ordered_of_check (Q := pre49) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam50 : cell50.Ordered cell51 :=
  Cell.ordered_of_check (Q := pre50) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam51 : cell51.Ordered cell52 :=
  Cell.ordered_of_check (Q := pre51) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam52 : cell52.Ordered cell53 :=
  Cell.ordered_of_check (Q := pre52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam53 : cell53.Ordered cell54 :=
  Cell.ordered_of_check (Q := pre53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam54 : cell54.Ordered cell55 :=
  Cell.ordered_of_check (Q := pre54) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam55 : cell55.Ordered cell56 :=
  Cell.ordered_of_check (Q := pre55) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam56 : cell56.Ordered cell57 :=
  Cell.ordered_of_check (Q := pre56) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam57 : cell57.Ordered cell58 :=
  Cell.ordered_of_check (Q := pre57) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam58 : cell58.Ordered cell59 :=
  Cell.ordered_of_check (Q := pre58) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam59 : cell59.Ordered cell60 :=
  Cell.ordered_of_check (Q := pre59) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Bellman.RightPilot.Arc25.Atlas
