import Bellman.SO2.S27.InteriorCells.ForceBlock60
import Bellman.SO2.S27.InteriorCells.ForceBlock65
import Bellman.SO2.S27.InteriorGates.Band60
import Bellman.SO2.S27.InteriorGates.Band61
import Bellman.SO2.S27.InteriorGates.Band62
import Bellman.SO2.S27.InteriorGates.Band63
import Bellman.SO2.S27.InteriorGates.Band64
import Bellman.SO2.S27.InteriorGates.Band65
import Bellman.SO2.S27.InteriorGates.Band66
import Bellman.SO2.S27.InteriorGates.Band67
import Bellman.SO2.S27.InteriorGates.Band68
import Bellman.SO2.S27.InteriorGates.Band69

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C60_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (131/500) (5241/20000) := lowCell ordered60 cert (by decide +kernel) (by decide +kernel)
end C60_0

namespace C60_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5241/20000) (2621/10000) := lowCell ordered60 cert (by decide +kernel) (by decide +kernel)
end C60_1

namespace C60_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2621/10000) (5243/20000) := lowCell ordered60 cert (by decide +kernel) (by decide +kernel)
end C60_2

namespace C60_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5243/20000) (1311/5000) := lowCell ordered60 cert (by decide +kernel) (by decide +kernel)
end C60_3

theorem band60 : ExactOn (131/500) (1311/5000) := (join (join C60_0.exactCell C60_1.exactCell) (join C60_2.exactCell C60_3.exactCell))

namespace C61_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1311/5000) (1049/4000) := lowCell ordered61 cert (by decide +kernel) (by decide +kernel)
end C61_0

namespace C61_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1049/4000) (2623/10000) := lowCell ordered61 cert (by decide +kernel) (by decide +kernel)
end C61_1

namespace C61_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2623/10000) (5247/20000) := lowCell ordered61 cert (by decide +kernel) (by decide +kernel)
end C61_2

namespace C61_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5247/20000) (164/625) := lowCell ordered61 cert (by decide +kernel) (by decide +kernel)
end C61_3

theorem band61 : ExactOn (1311/5000) (164/625) := (join (join C61_0.exactCell C61_1.exactCell) (join C61_2.exactCell C61_3.exactCell))

namespace C62_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (164/625) (5249/20000) := lowCell ordered62 cert (by decide +kernel) (by decide +kernel)
end C62_0

namespace C62_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5249/20000) (21/80) := lowCell ordered62 cert (by decide +kernel) (by decide +kernel)
end C62_1

namespace C62_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (21/80) (5251/20000) := lowCell ordered62 cert (by decide +kernel) (by decide +kernel)
end C62_2

namespace C62_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5251/20000) (1313/5000) := lowCell ordered62 cert (by decide +kernel) (by decide +kernel)
end C62_3

theorem band62 : ExactOn (164/625) (1313/5000) := (join (join C62_0.exactCell C62_1.exactCell) (join C62_2.exactCell C62_3.exactCell))

namespace C63_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1313/5000) (5253/20000) := lowCell ordered63 cert (by decide +kernel) (by decide +kernel)
end C63_0

namespace C63_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5253/20000) (2627/10000) := lowCell ordered63 cert (by decide +kernel) (by decide +kernel)
end C63_1

namespace C63_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2627/10000) (1051/4000) := lowCell ordered63 cert (by decide +kernel) (by decide +kernel)
end C63_2

namespace C63_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1051/4000) (657/2500) := lowCell ordered63 cert (by decide +kernel) (by decide +kernel)
end C63_3

theorem band63 : ExactOn (1313/5000) (657/2500) := (join (join C63_0.exactCell C63_1.exactCell) (join C63_2.exactCell C63_3.exactCell))

namespace C64_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (657/2500) (5257/20000) := lowCell ordered64 cert (by decide +kernel) (by decide +kernel)
end C64_0

namespace C64_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5257/20000) (2629/10000) := lowCell ordered64 cert (by decide +kernel) (by decide +kernel)
end C64_1

namespace C64_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2629/10000) (5259/20000) := lowCell ordered64 cert (by decide +kernel) (by decide +kernel)
end C64_2

namespace C64_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5259/20000) (263/1000) := lowCell ordered64 cert (by decide +kernel) (by decide +kernel)
end C64_3

theorem band64 : ExactOn (657/2500) (263/1000) := (join (join C64_0.exactCell C64_1.exactCell) (join C64_2.exactCell C64_3.exactCell))

namespace C65_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (263/1000) (5261/20000) := lowCell ordered65 cert (by decide +kernel) (by decide +kernel)
end C65_0

namespace C65_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5261/20000) (2631/10000) := lowCell ordered65 cert (by decide +kernel) (by decide +kernel)
end C65_1

namespace C65_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2631/10000) (5263/20000) := lowCell ordered65 cert (by decide +kernel) (by decide +kernel)
end C65_2

namespace C65_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5263/20000) (329/1250) := lowCell ordered65 cert (by decide +kernel) (by decide +kernel)
end C65_3

theorem band65 : ExactOn (263/1000) (329/1250) := (join (join C65_0.exactCell C65_1.exactCell) (join C65_2.exactCell C65_3.exactCell))

namespace C66_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (329/1250) (1053/4000) := lowCell ordered66 cert (by decide +kernel) (by decide +kernel)
end C66_0

namespace C66_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1053/4000) (2633/10000) := lowCell ordered66 cert (by decide +kernel) (by decide +kernel)
end C66_1

namespace C66_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2633/10000) (5267/20000) := lowCell ordered66 cert (by decide +kernel) (by decide +kernel)
end C66_2

namespace C66_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5267/20000) (1317/5000) := lowCell ordered66 cert (by decide +kernel) (by decide +kernel)
end C66_3

theorem band66 : ExactOn (329/1250) (1317/5000) := (join (join C66_0.exactCell C66_1.exactCell) (join C66_2.exactCell C66_3.exactCell))

namespace C67_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1317/5000) (5269/20000) := lowCell ordered67 cert (by decide +kernel) (by decide +kernel)
end C67_0

namespace C67_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5269/20000) (527/2000) := lowCell ordered67 cert (by decide +kernel) (by decide +kernel)
end C67_1

namespace C67_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (527/2000) (5271/20000) := lowCell ordered67 cert (by decide +kernel) (by decide +kernel)
end C67_2

namespace C67_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5271/20000) (659/2500) := lowCell ordered67 cert (by decide +kernel) (by decide +kernel)
end C67_3

theorem band67 : ExactOn (1317/5000) (659/2500) := (join (join C67_0.exactCell C67_1.exactCell) (join C67_2.exactCell C67_3.exactCell))

namespace C68_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (659/2500) (5273/20000) := lowCell ordered68 cert (by decide +kernel) (by decide +kernel)
end C68_0

namespace C68_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5273/20000) (2637/10000) := lowCell ordered68 cert (by decide +kernel) (by decide +kernel)
end C68_1

namespace C68_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2637/10000) (211/800) := lowCell ordered68 cert (by decide +kernel) (by decide +kernel)
end C68_2

namespace C68_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (211/800) (1319/5000) := lowCell ordered68 cert (by decide +kernel) (by decide +kernel)
end C68_3

theorem band68 : ExactOn (659/2500) (1319/5000) := (join (join C68_0.exactCell C68_1.exactCell) (join C68_2.exactCell C68_3.exactCell))

namespace C69_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1319/5000) (5277/20000) := lowCell ordered69 cert (by decide +kernel) (by decide +kernel)
end C69_0

namespace C69_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5277/20000) (2639/10000) := lowCell ordered69 cert (by decide +kernel) (by decide +kernel)
end C69_1

namespace C69_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2639/10000) (5279/20000) := lowCell ordered69 cert (by decide +kernel) (by decide +kernel)
end C69_2

namespace C69_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5279/20000) (33/125) := lowCell ordered69 cert (by decide +kernel) (by decide +kernel)
end C69_3

theorem band69 : ExactOn (1319/5000) (33/125) := (join (join C69_0.exactCell C69_1.exactCell) (join C69_2.exactCell C69_3.exactCell))

theorem chunk60 : ExactOn (131/500) (33/125) := (join (join (join band60 band61) (join band62 (join band63 band64))) (join (join band65 band66) (join band67 (join band68 band69))))

end Bellman.SO2.S27.InteriorCells
