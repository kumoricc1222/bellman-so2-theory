import Bellman.SO2.S27.InteriorCells.ForceBlock50
import Bellman.SO2.S27.InteriorCells.ForceBlock55
import Bellman.SO2.S27.InteriorGates.Band50
import Bellman.SO2.S27.InteriorGates.Band51
import Bellman.SO2.S27.InteriorGates.Band52
import Bellman.SO2.S27.InteriorGates.Band53
import Bellman.SO2.S27.InteriorGates.Band54
import Bellman.SO2.S27.InteriorGates.Band55
import Bellman.SO2.S27.InteriorGates.Band56
import Bellman.SO2.S27.InteriorGates.Band57
import Bellman.SO2.S27.InteriorGates.Band58
import Bellman.SO2.S27.InteriorGates.Band59

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C50_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (13/50) (2601/10000) := lowCell ordered50 cert (by decide +kernel) (by decide +kernel)
end C50_0

namespace C50_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2601/10000) (1301/5000) := lowCell ordered50 cert (by decide +kernel) (by decide +kernel)
end C50_1

theorem band50 : ExactOn (13/50) (1301/5000) := (join C50_0.exactCell C50_1.exactCell)

namespace C51_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1301/5000) (2603/10000) := lowCell ordered51 cert (by decide +kernel) (by decide +kernel)
end C51_0

namespace C51_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2603/10000) (651/2500) := lowCell ordered51 cert (by decide +kernel) (by decide +kernel)
end C51_1

theorem band51 : ExactOn (1301/5000) (651/2500) := (join C51_0.exactCell C51_1.exactCell)

namespace C52_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (651/2500) (521/2000) := lowCell ordered52 cert (by decide +kernel) (by decide +kernel)
end C52_0

namespace C52_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (521/2000) (1303/5000) := lowCell ordered52 cert (by decide +kernel) (by decide +kernel)
end C52_1

theorem band52 : ExactOn (651/2500) (1303/5000) := (join C52_0.exactCell C52_1.exactCell)

namespace C53_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1303/5000) (2607/10000) := lowCell ordered53 cert (by decide +kernel) (by decide +kernel)
end C53_0

namespace C53_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2607/10000) (163/625) := lowCell ordered53 cert (by decide +kernel) (by decide +kernel)
end C53_1

theorem band53 : ExactOn (1303/5000) (163/625) := (join C53_0.exactCell C53_1.exactCell)

namespace C54_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (163/625) (2609/10000) := lowCell ordered54 cert (by decide +kernel) (by decide +kernel)
end C54_0

namespace C54_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2609/10000) (261/1000) := lowCell ordered54 cert (by decide +kernel) (by decide +kernel)
end C54_1

theorem band54 : ExactOn (163/625) (261/1000) := (join C54_0.exactCell C54_1.exactCell)

namespace C55_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (261/1000) (2611/10000) := lowCell ordered55 cert (by decide +kernel) (by decide +kernel)
end C55_0

namespace C55_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2611/10000) (653/2500) := lowCell ordered55 cert (by decide +kernel) (by decide +kernel)
end C55_1

theorem band55 : ExactOn (261/1000) (653/2500) := (join C55_0.exactCell C55_1.exactCell)

namespace C56_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (653/2500) (2613/10000) := lowCell ordered56 cert (by decide +kernel) (by decide +kernel)
end C56_0

namespace C56_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2613/10000) (1307/5000) := lowCell ordered56 cert (by decide +kernel) (by decide +kernel)
end C56_1

theorem band56 : ExactOn (653/2500) (1307/5000) := (join C56_0.exactCell C56_1.exactCell)

namespace C57_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1307/5000) (523/2000) := lowCell ordered57 cert (by decide +kernel) (by decide +kernel)
end C57_0

namespace C57_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (523/2000) (327/1250) := lowCell ordered57 cert (by decide +kernel) (by decide +kernel)
end C57_1

theorem band57 : ExactOn (1307/5000) (327/1250) := (join C57_0.exactCell C57_1.exactCell)

namespace C58_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (327/1250) (5233/20000) := lowCell ordered58 cert (by decide +kernel) (by decide +kernel)
end C58_0

namespace C58_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5233/20000) (2617/10000) := lowCell ordered58 cert (by decide +kernel) (by decide +kernel)
end C58_1

namespace C58_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2617/10000) (1309/5000) := lowCell ordered58 cert (by decide +kernel) (by decide +kernel)
end C58_2

theorem band58 : ExactOn (327/1250) (1309/5000) := (join C58_0.exactCell (join C58_1.exactCell C58_2.exactCell))

namespace C59_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1309/5000) (5237/20000) := lowCell ordered59 cert (by decide +kernel) (by decide +kernel)
end C59_0

namespace C59_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5237/20000) (2619/10000) := lowCell ordered59 cert (by decide +kernel) (by decide +kernel)
end C59_1

namespace C59_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2619/10000) (5239/20000) := lowCell ordered59 cert (by decide +kernel) (by decide +kernel)
end C59_2

namespace C59_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5239/20000) (131/500) := lowCell ordered59 cert (by decide +kernel) (by decide +kernel)
end C59_3

theorem band59 : ExactOn (1309/5000) (131/500) := (join (join C59_0.exactCell C59_1.exactCell) (join C59_2.exactCell C59_3.exactCell))

theorem chunk50 : ExactOn (13/50) (131/500) := (join (join (join band50 band51) (join band52 (join band53 band54))) (join (join band55 band56) (join band57 (join band58 band59))))

end Bellman.SO2.S27.InteriorCells
