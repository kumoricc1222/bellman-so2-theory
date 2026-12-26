import Bellman.SO2.S27.InteriorCells.ForceBlock70
import Bellman.SO2.S27.InteriorCells.ForceBlock75
import Bellman.SO2.S27.InteriorGates.Band70
import Bellman.SO2.S27.InteriorGates.Band71
import Bellman.SO2.S27.InteriorGates.Band72
import Bellman.SO2.S27.InteriorGates.Band73
import Bellman.SO2.S27.InteriorGates.Band74
import Bellman.SO2.S27.InteriorGates.Band75
import Bellman.SO2.S27.InteriorGates.Band76
import Bellman.SO2.S27.InteriorGates.Band77
import Bellman.SO2.S27.InteriorGates.Band78
import Bellman.SO2.S27.InteriorGates.Band79

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C70_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (33/125) (5281/20000) := lowCell ordered70 cert (by decide +kernel) (by decide +kernel)
end C70_0

namespace C70_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5281/20000) (2641/10000) := lowCell ordered70 cert (by decide +kernel) (by decide +kernel)
end C70_1

namespace C70_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2641/10000) (5283/20000) := lowCell ordered70 cert (by decide +kernel) (by decide +kernel)
end C70_2

namespace C70_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5283/20000) (1321/5000) := lowCell ordered70 cert (by decide +kernel) (by decide +kernel)
end C70_3

theorem band70 : ExactOn (33/125) (1321/5000) := (join (join C70_0.exactCell C70_1.exactCell) (join C70_2.exactCell C70_3.exactCell))

namespace C71_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1321/5000) (1057/4000) := lowCell ordered71 cert (by decide +kernel) (by decide +kernel)
end C71_0

namespace C71_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1057/4000) (2643/10000) := lowCell ordered71 cert (by decide +kernel) (by decide +kernel)
end C71_1

namespace C71_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2643/10000) (5287/20000) := lowCell ordered71 cert (by decide +kernel) (by decide +kernel)
end C71_2

namespace C71_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5287/20000) (661/2500) := lowCell ordered71 cert (by decide +kernel) (by decide +kernel)
end C71_3

theorem band71 : ExactOn (1321/5000) (661/2500) := (join (join C71_0.exactCell C71_1.exactCell) (join C71_2.exactCell C71_3.exactCell))

namespace C72_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (661/2500) (5289/20000) := lowCell ordered72 cert (by decide +kernel) (by decide +kernel)
end C72_0

namespace C72_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5289/20000) (529/2000) := lowCell ordered72 cert (by decide +kernel) (by decide +kernel)
end C72_1

namespace C72_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (529/2000) (5291/20000) := lowCell ordered72 cert (by decide +kernel) (by decide +kernel)
end C72_2

namespace C72_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5291/20000) (1323/5000) := lowCell ordered72 cert (by decide +kernel) (by decide +kernel)
end C72_3

theorem band72 : ExactOn (661/2500) (1323/5000) := (join (join C72_0.exactCell C72_1.exactCell) (join C72_2.exactCell C72_3.exactCell))

namespace C73_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1323/5000) (5293/20000) := lowCell ordered73 cert (by decide +kernel) (by decide +kernel)
end C73_0

namespace C73_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5293/20000) (2647/10000) := lowCell ordered73 cert (by decide +kernel) (by decide +kernel)
end C73_1

namespace C73_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2647/10000) (1059/4000) := lowCell ordered73 cert (by decide +kernel) (by decide +kernel)
end C73_2

namespace C73_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1059/4000) (331/1250) := lowCell ordered73 cert (by decide +kernel) (by decide +kernel)
end C73_3

theorem band73 : ExactOn (1323/5000) (331/1250) := (join (join C73_0.exactCell C73_1.exactCell) (join C73_2.exactCell C73_3.exactCell))

namespace C74_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (331/1250) (5297/20000) := lowCell ordered74 cert (by decide +kernel) (by decide +kernel)
end C74_0

namespace C74_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5297/20000) (2649/10000) := lowCell ordered74 cert (by decide +kernel) (by decide +kernel)
end C74_1

namespace C74_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2649/10000) (5299/20000) := lowCell ordered74 cert (by decide +kernel) (by decide +kernel)
end C74_2

namespace C74_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5299/20000) (53/200) := lowCell ordered74 cert (by decide +kernel) (by decide +kernel)
end C74_3

theorem band74 : ExactOn (331/1250) (53/200) := (join (join C74_0.exactCell C74_1.exactCell) (join C74_2.exactCell C74_3.exactCell))

namespace C75_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (53/200) (5301/20000) := lowCell ordered75 cert (by decide +kernel) (by decide +kernel)
end C75_0

namespace C75_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5301/20000) (2651/10000) := lowCell ordered75 cert (by decide +kernel) (by decide +kernel)
end C75_1

namespace C75_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2651/10000) (5303/20000) := lowCell ordered75 cert (by decide +kernel) (by decide +kernel)
end C75_2

namespace C75_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5303/20000) (663/2500) := lowCell ordered75 cert (by decide +kernel) (by decide +kernel)
end C75_3

theorem band75 : ExactOn (53/200) (663/2500) := (join (join C75_0.exactCell C75_1.exactCell) (join C75_2.exactCell C75_3.exactCell))

namespace C76_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (663/2500) (1061/4000) := lowCell ordered76 cert (by decide +kernel) (by decide +kernel)
end C76_0

namespace C76_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1061/4000) (2653/10000) := lowCell ordered76 cert (by decide +kernel) (by decide +kernel)
end C76_1

namespace C76_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2653/10000) (5307/20000) := lowCell ordered76 cert (by decide +kernel) (by decide +kernel)
end C76_2

namespace C76_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5307/20000) (1327/5000) := lowCell ordered76 cert (by decide +kernel) (by decide +kernel)
end C76_3

theorem band76 : ExactOn (663/2500) (1327/5000) := (join (join C76_0.exactCell C76_1.exactCell) (join C76_2.exactCell C76_3.exactCell))

namespace C77_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1327/5000) (5309/20000) := lowCell ordered77 cert (by decide +kernel) (by decide +kernel)
end C77_0

namespace C77_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5309/20000) (531/2000) := lowCell ordered77 cert (by decide +kernel) (by decide +kernel)
end C77_1

namespace C77_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (531/2000) (5311/20000) := lowCell ordered77 cert (by decide +kernel) (by decide +kernel)
end C77_2

namespace C77_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5311/20000) (166/625) := lowCell ordered77 cert (by decide +kernel) (by decide +kernel)
end C77_3

theorem band77 : ExactOn (1327/5000) (166/625) := (join (join C77_0.exactCell C77_1.exactCell) (join C77_2.exactCell C77_3.exactCell))

namespace C78_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (166/625) (5313/20000) := lowCell ordered78 cert (by decide +kernel) (by decide +kernel)
end C78_0

namespace C78_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5313/20000) (2657/10000) := lowCell ordered78 cert (by decide +kernel) (by decide +kernel)
end C78_1

namespace C78_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2657/10000) (1063/4000) := lowCell ordered78 cert (by decide +kernel) (by decide +kernel)
end C78_2

namespace C78_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1063/4000) (1329/5000) := lowCell ordered78 cert (by decide +kernel) (by decide +kernel)
end C78_3

theorem band78 : ExactOn (166/625) (1329/5000) := (join (join C78_0.exactCell C78_1.exactCell) (join C78_2.exactCell C78_3.exactCell))

namespace C79_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1329/5000) (5317/20000) := lowCell ordered79 cert (by decide +kernel) (by decide +kernel)
end C79_0

namespace C79_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5317/20000) (2659/10000) := lowCell ordered79 cert (by decide +kernel) (by decide +kernel)
end C79_1

namespace C79_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2659/10000) (5319/20000) := lowCell ordered79 cert (by decide +kernel) (by decide +kernel)
end C79_2

namespace C79_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5319/20000) (133/500) := lowCell ordered79 cert (by decide +kernel) (by decide +kernel)
end C79_3

theorem band79 : ExactOn (1329/5000) (133/500) := (join (join C79_0.exactCell C79_1.exactCell) (join C79_2.exactCell C79_3.exactCell))

theorem chunk70 : ExactOn (33/125) (133/500) := (join (join (join band70 band71) (join band72 (join band73 band74))) (join (join band75 band76) (join band77 (join band78 band79))))

end Bellman.SO2.S27.InteriorCells
