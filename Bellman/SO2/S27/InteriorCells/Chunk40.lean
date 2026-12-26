import Bellman.SO2.S27.InteriorCells.ForceBlock40
import Bellman.SO2.S27.InteriorCells.ForceBlock45
import Bellman.SO2.S27.InteriorGates.Band40
import Bellman.SO2.S27.InteriorGates.Band41
import Bellman.SO2.S27.InteriorGates.Band42
import Bellman.SO2.S27.InteriorGates.Band43
import Bellman.SO2.S27.InteriorGates.Band44
import Bellman.SO2.S27.InteriorGates.Band45
import Bellman.SO2.S27.InteriorGates.Band46
import Bellman.SO2.S27.InteriorGates.Band47
import Bellman.SO2.S27.InteriorGates.Band48
import Bellman.SO2.S27.InteriorGates.Band49

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C40_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (129/500) (2581/10000) := lowCell ordered40 cert (by decide +kernel) (by decide +kernel)
end C40_0

namespace C40_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2581/10000) (1291/5000) := lowCell ordered40 cert (by decide +kernel) (by decide +kernel)
end C40_1

theorem band40 : ExactOn (129/500) (1291/5000) := (join C40_0.exactCell C40_1.exactCell)

namespace C41_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1291/5000) (2583/10000) := lowCell ordered41 cert (by decide +kernel) (by decide +kernel)
end C41_0

namespace C41_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2583/10000) (323/1250) := lowCell ordered41 cert (by decide +kernel) (by decide +kernel)
end C41_1

theorem band41 : ExactOn (1291/5000) (323/1250) := (join C41_0.exactCell C41_1.exactCell)

namespace C42_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (323/1250) (517/2000) := lowCell ordered42 cert (by decide +kernel) (by decide +kernel)
end C42_0

namespace C42_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (517/2000) (1293/5000) := lowCell ordered42 cert (by decide +kernel) (by decide +kernel)
end C42_1

theorem band42 : ExactOn (323/1250) (1293/5000) := (join C42_0.exactCell C42_1.exactCell)

namespace C43_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1293/5000) (2587/10000) := lowCell ordered43 cert (by decide +kernel) (by decide +kernel)
end C43_0

namespace C43_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2587/10000) (647/2500) := lowCell ordered43 cert (by decide +kernel) (by decide +kernel)
end C43_1

theorem band43 : ExactOn (1293/5000) (647/2500) := (join C43_0.exactCell C43_1.exactCell)

namespace C44_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (647/2500) (2589/10000) := lowCell ordered44 cert (by decide +kernel) (by decide +kernel)
end C44_0

namespace C44_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2589/10000) (259/1000) := lowCell ordered44 cert (by decide +kernel) (by decide +kernel)
end C44_1

theorem band44 : ExactOn (647/2500) (259/1000) := (join C44_0.exactCell C44_1.exactCell)

namespace C45_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (259/1000) (2591/10000) := lowCell ordered45 cert (by decide +kernel) (by decide +kernel)
end C45_0

namespace C45_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2591/10000) (162/625) := lowCell ordered45 cert (by decide +kernel) (by decide +kernel)
end C45_1

theorem band45 : ExactOn (259/1000) (162/625) := (join C45_0.exactCell C45_1.exactCell)

namespace C46_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (162/625) (2593/10000) := lowCell ordered46 cert (by decide +kernel) (by decide +kernel)
end C46_0

namespace C46_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2593/10000) (1297/5000) := lowCell ordered46 cert (by decide +kernel) (by decide +kernel)
end C46_1

theorem band46 : ExactOn (162/625) (1297/5000) := (join C46_0.exactCell C46_1.exactCell)

namespace C47_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1297/5000) (519/2000) := lowCell ordered47 cert (by decide +kernel) (by decide +kernel)
end C47_0

namespace C47_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (519/2000) (649/2500) := lowCell ordered47 cert (by decide +kernel) (by decide +kernel)
end C47_1

theorem band47 : ExactOn (1297/5000) (649/2500) := (join C47_0.exactCell C47_1.exactCell)

namespace C48_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (649/2500) (2597/10000) := lowCell ordered48 cert (by decide +kernel) (by decide +kernel)
end C48_0

namespace C48_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2597/10000) (1299/5000) := lowCell ordered48 cert (by decide +kernel) (by decide +kernel)
end C48_1

theorem band48 : ExactOn (649/2500) (1299/5000) := (join C48_0.exactCell C48_1.exactCell)

namespace C49_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1299/5000) (2599/10000) := lowCell ordered49 cert (by decide +kernel) (by decide +kernel)
end C49_0

namespace C49_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2599/10000) (13/50) := lowCell ordered49 cert (by decide +kernel) (by decide +kernel)
end C49_1

theorem band49 : ExactOn (1299/5000) (13/50) := (join C49_0.exactCell C49_1.exactCell)

theorem chunk40 : ExactOn (129/500) (13/50) := (join (join (join band40 band41) (join band42 (join band43 band44))) (join (join band45 band46) (join band47 (join band48 band49))))

end Bellman.SO2.S27.InteriorCells
