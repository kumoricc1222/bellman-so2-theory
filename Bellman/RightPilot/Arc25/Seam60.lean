import Bellman.RightPilot.Arc25.Seams
import Bellman.RightPilot.Arc25.Roots60
import Bellman.RightPilot.Arc25.Data75

namespace Bellman.RightPilot.Arc25.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

theorem seam60 : cell60.Ordered cell61 :=
  Cell.ordered_of_check (Q := pre60) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam61 : cell61.Ordered cell62 :=
  Cell.ordered_of_check (Q := pre61) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam62 : cell62.Ordered cell63 :=
  Cell.ordered_of_check (Q := pre62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam63 : cell63.Ordered cell64 :=
  Cell.ordered_of_check (Q := pre63) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam64 : cell64.Ordered cell65 :=
  Cell.ordered_of_check (Q := pre64) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam65 : cell65.Ordered cell66 :=
  Cell.ordered_of_check (Q := pre65) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam66 : cell66.Ordered cell67 :=
  Cell.ordered_of_check (Q := pre66) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam67 : cell67.Ordered cell68 :=
  Cell.ordered_of_check (Q := pre67) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam68 : cell68.Ordered cell69 :=
  Cell.ordered_of_check (Q := pre68) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam69 : cell69.Ordered cell70 :=
  Cell.ordered_of_check (Q := pre69) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam70 : cell70.Ordered cell71 :=
  Cell.ordered_of_check (Q := pre70) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam71 : cell71.Ordered cell72 :=
  Cell.ordered_of_check (Q := pre71) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam72 : cell72.Ordered cell73 :=
  Cell.ordered_of_check (Q := pre72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam73 : cell73.Ordered cell74 :=
  Cell.ordered_of_check (Q := pre73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seam74 : cell74.Ordered cell75 :=
  Cell.ordered_of_check (Q := pre74) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Bellman.RightPilot.Arc25.Atlas
