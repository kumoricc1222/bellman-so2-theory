import Bellman.SO2.S27.InteriorCells.ForceBlock30
import Bellman.SO2.S27.InteriorCells.ForceBlock35
import Bellman.SO2.S27.InteriorGates.Band30
import Bellman.SO2.S27.InteriorGates.Band31
import Bellman.SO2.S27.InteriorGates.Band32
import Bellman.SO2.S27.InteriorGates.Band33
import Bellman.SO2.S27.InteriorGates.Band34
import Bellman.SO2.S27.InteriorGates.Band35
import Bellman.SO2.S27.InteriorGates.Band36
import Bellman.SO2.S27.InteriorGates.Band37
import Bellman.SO2.S27.InteriorGates.Band38
import Bellman.SO2.S27.InteriorGates.Band39

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C30_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (32/125) (2561/10000) := lowCell ordered30 cert (by decide +kernel) (by decide +kernel)
end C30_0

namespace C30_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2561/10000) (1281/5000) := lowCell ordered30 cert (by decide +kernel) (by decide +kernel)
end C30_1

theorem band30 : ExactOn (32/125) (1281/5000) := (join C30_0.exactCell C30_1.exactCell)

namespace C31_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1281/5000) (2563/10000) := lowCell ordered31 cert (by decide +kernel) (by decide +kernel)
end C31_0

namespace C31_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2563/10000) (641/2500) := lowCell ordered31 cert (by decide +kernel) (by decide +kernel)
end C31_1

theorem band31 : ExactOn (1281/5000) (641/2500) := (join C31_0.exactCell C31_1.exactCell)

namespace C32_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (641/2500) (513/2000) := lowCell ordered32 cert (by decide +kernel) (by decide +kernel)
end C32_0

namespace C32_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (513/2000) (1283/5000) := lowCell ordered32 cert (by decide +kernel) (by decide +kernel)
end C32_1

theorem band32 : ExactOn (641/2500) (1283/5000) := (join C32_0.exactCell C32_1.exactCell)

namespace C33_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1283/5000) (2567/10000) := lowCell ordered33 cert (by decide +kernel) (by decide +kernel)
end C33_0

namespace C33_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2567/10000) (321/1250) := lowCell ordered33 cert (by decide +kernel) (by decide +kernel)
end C33_1

theorem band33 : ExactOn (1283/5000) (321/1250) := (join C33_0.exactCell C33_1.exactCell)

namespace C34_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (321/1250) (2569/10000) := lowCell ordered34 cert (by decide +kernel) (by decide +kernel)
end C34_0

namespace C34_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2569/10000) (257/1000) := lowCell ordered34 cert (by decide +kernel) (by decide +kernel)
end C34_1

theorem band34 : ExactOn (321/1250) (257/1000) := (join C34_0.exactCell C34_1.exactCell)

namespace C35_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (257/1000) (2571/10000) := lowCell ordered35 cert (by decide +kernel) (by decide +kernel)
end C35_0

namespace C35_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2571/10000) (643/2500) := lowCell ordered35 cert (by decide +kernel) (by decide +kernel)
end C35_1

theorem band35 : ExactOn (257/1000) (643/2500) := (join C35_0.exactCell C35_1.exactCell)

namespace C36_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (643/2500) (2573/10000) := lowCell ordered36 cert (by decide +kernel) (by decide +kernel)
end C36_0

namespace C36_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2573/10000) (1287/5000) := lowCell ordered36 cert (by decide +kernel) (by decide +kernel)
end C36_1

theorem band36 : ExactOn (643/2500) (1287/5000) := (join C36_0.exactCell C36_1.exactCell)

namespace C37_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1287/5000) (103/400) := lowCell ordered37 cert (by decide +kernel) (by decide +kernel)
end C37_0

namespace C37_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (103/400) (161/625) := lowCell ordered37 cert (by decide +kernel) (by decide +kernel)
end C37_1

theorem band37 : ExactOn (1287/5000) (161/625) := (join C37_0.exactCell C37_1.exactCell)

namespace C38_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (161/625) (2577/10000) := lowCell ordered38 cert (by decide +kernel) (by decide +kernel)
end C38_0

namespace C38_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2577/10000) (1289/5000) := lowCell ordered38 cert (by decide +kernel) (by decide +kernel)
end C38_1

theorem band38 : ExactOn (161/625) (1289/5000) := (join C38_0.exactCell C38_1.exactCell)

namespace C39_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1289/5000) (2579/10000) := lowCell ordered39 cert (by decide +kernel) (by decide +kernel)
end C39_0

namespace C39_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2579/10000) (129/500) := lowCell ordered39 cert (by decide +kernel) (by decide +kernel)
end C39_1

theorem band39 : ExactOn (1289/5000) (129/500) := (join C39_0.exactCell C39_1.exactCell)

theorem chunk30 : ExactOn (32/125) (129/500) := (join (join (join band30 band31) (join band32 (join band33 band34))) (join (join band35 band36) (join band37 (join band38 band39))))

end Bellman.SO2.S27.InteriorCells
