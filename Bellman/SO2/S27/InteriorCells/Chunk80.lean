import Bellman.SO2.S27.InteriorCells.ForceBlock80
import Bellman.SO2.S27.InteriorCells.ForceBlock85
import Bellman.SO2.S27.InteriorGates.Band80
import Bellman.SO2.S27.InteriorGates.Band81
import Bellman.SO2.S27.InteriorGates.Band82
import Bellman.SO2.S27.InteriorGates.Band83
import Bellman.SO2.S27.InteriorGates.Band84
import Bellman.SO2.S27.InteriorGates.Band85
import Bellman.SO2.S27.InteriorGates.Band86
import Bellman.SO2.S27.InteriorGates.Band87
import Bellman.SO2.S27.InteriorGates.Band88
import Bellman.SO2.S27.InteriorGates.Band89

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C80_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (133/500) (5321/20000) := lowCell ordered80 cert (by decide +kernel) (by decide +kernel)
end C80_0

namespace C80_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5321/20000) (2661/10000) := lowCell ordered80 cert (by decide +kernel) (by decide +kernel)
end C80_1

namespace C80_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2661/10000) (5323/20000) := lowCell ordered80 cert (by decide +kernel) (by decide +kernel)
end C80_2

namespace C80_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5323/20000) (1331/5000) := lowCell ordered80 cert (by decide +kernel) (by decide +kernel)
end C80_3

theorem band80 : ExactOn (133/500) (1331/5000) := (join (join C80_0.exactCell C80_1.exactCell) (join C80_2.exactCell C80_3.exactCell))

namespace C81_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1331/5000) (10649/40000) := lowCell ordered81 cert (by decide +kernel) (by decide +kernel)
end C81_0

namespace C81_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10649/40000) (213/800) := lowCell ordered81 cert (by decide +kernel) (by decide +kernel)
end C81_1

namespace C81_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (213/800) (2663/10000) := lowCell ordered81 cert (by decide +kernel) (by decide +kernel)
end C81_2

namespace C81_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2663/10000) (5327/20000) := lowCell ordered81 cert (by decide +kernel) (by decide +kernel)
end C81_3

namespace C81_4
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5327/20000) (333/1250) := lowCell ordered81 cert (by decide +kernel) (by decide +kernel)
end C81_4

theorem band81 : ExactOn (1331/5000) (333/1250) := (join (join C81_0.exactCell C81_1.exactCell) (join C81_2.exactCell (join C81_3.exactCell C81_4.exactCell)))

namespace C82_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (333/1250) (10657/40000) := lowCell ordered82 cert (by decide +kernel) (by decide +kernel)
end C82_0

namespace C82_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10657/40000) (5329/20000) := lowCell ordered82 cert (by decide +kernel) (by decide +kernel)
end C82_1

namespace C82_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5329/20000) (10659/40000) := lowCell ordered82 cert (by decide +kernel) (by decide +kernel)
end C82_2

namespace C82_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10659/40000) (533/2000) := lowCell ordered82 cert (by decide +kernel) (by decide +kernel)
end C82_3

namespace C82_4
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (533/2000) (5331/20000) := lowCell ordered82 cert (by decide +kernel) (by decide +kernel)
end C82_4

namespace C82_5
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5331/20000) (10663/40000) := lowCell ordered82 cert (by decide +kernel) (by decide +kernel)
end C82_5

namespace C82_6
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10663/40000) (1333/5000) := lowCell ordered82 cert (by decide +kernel) (by decide +kernel)
end C82_6

theorem band82 : ExactOn (333/1250) (1333/5000) := (join (join C82_0.exactCell (join C82_1.exactCell C82_2.exactCell)) (join (join C82_3.exactCell C82_4.exactCell) (join C82_5.exactCell C82_6.exactCell)))

namespace C83_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1333/5000) (2133/8000) := lowCell ordered83 cert (by decide +kernel) (by decide +kernel)
end C83_0

namespace C83_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2133/8000) (5333/20000) := lowCell ordered83 cert (by decide +kernel) (by decide +kernel)
end C83_1

namespace C83_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5333/20000) (10667/40000) := lowCell ordered83 cert (by decide +kernel) (by decide +kernel)
end C83_2

namespace C83_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10667/40000) (2667/10000) := lowCell ordered83 cert (by decide +kernel) (by decide +kernel)
end C83_3

namespace C83_4
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2667/10000) (10669/40000) := lowCell ordered83 cert (by decide +kernel) (by decide +kernel)
end C83_4

namespace C83_5
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10669/40000) (1067/4000) := lowCell ordered83 cert (by decide +kernel) (by decide +kernel)
end C83_5

namespace C83_6
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1067/4000) (10671/40000) := lowCell ordered83 cert (by decide +kernel) (by decide +kernel)
end C83_6

namespace C83_7
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10671/40000) (667/2500) := lowCell ordered83 cert (by decide +kernel) (by decide +kernel)
end C83_7

theorem band83 : ExactOn (1333/5000) (667/2500) := (join (join (join C83_0.exactCell C83_1.exactCell) (join C83_2.exactCell C83_3.exactCell)) (join (join C83_4.exactCell C83_5.exactCell) (join C83_6.exactCell C83_7.exactCell)))

namespace C84_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (667/2500) (10673/40000) := lowCell ordered84 cert (by decide +kernel) (by decide +kernel)
end C84_0

namespace C84_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10673/40000) (5337/20000) := lowCell ordered84 cert (by decide +kernel) (by decide +kernel)
end C84_1

namespace C84_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5337/20000) (427/1600) := lowCell ordered84 cert (by decide +kernel) (by decide +kernel)
end C84_2

namespace C84_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (427/1600) (2669/10000) := lowCell ordered84 cert (by decide +kernel) (by decide +kernel)
end C84_3

namespace C84_4
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2669/10000) (10677/40000) := lowCell ordered84 cert (by decide +kernel) (by decide +kernel)
end C84_4

namespace C84_5
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10677/40000) (5339/20000) := lowCell ordered84 cert (by decide +kernel) (by decide +kernel)
end C84_5

namespace C84_6
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5339/20000) (10679/40000) := lowCell ordered84 cert (by decide +kernel) (by decide +kernel)
end C84_6

namespace C84_7
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10679/40000) (267/1000) := lowCell ordered84 cert (by decide +kernel) (by decide +kernel)
end C84_7

theorem band84 : ExactOn (667/2500) (267/1000) := (join (join (join C84_0.exactCell C84_1.exactCell) (join C84_2.exactCell C84_3.exactCell)) (join (join C84_4.exactCell C84_5.exactCell) (join C84_6.exactCell C84_7.exactCell)))

namespace C85_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (267/1000) (10681/40000) := lowCell ordered85 cert (by decide +kernel) (by decide +kernel)
end C85_0

namespace C85_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10681/40000) (5341/20000) := lowCell ordered85 cert (by decide +kernel) (by decide +kernel)
end C85_1

namespace C85_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5341/20000) (10683/40000) := lowCell ordered85 cert (by decide +kernel) (by decide +kernel)
end C85_2

namespace C85_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10683/40000) (2671/10000) := lowCell ordered85 cert (by decide +kernel) (by decide +kernel)
end C85_3

namespace C85_4
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2671/10000) (2137/8000) := lowCell ordered85 cert (by decide +kernel) (by decide +kernel)
end C85_4

namespace C85_5
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2137/8000) (5343/20000) := lowCell ordered85 cert (by decide +kernel) (by decide +kernel)
end C85_5

namespace C85_6
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5343/20000) (10687/40000) := lowCell ordered85 cert (by decide +kernel) (by decide +kernel)
end C85_6

namespace C85_7
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10687/40000) (167/625) := lowCell ordered85 cert (by decide +kernel) (by decide +kernel)
end C85_7

theorem band85 : ExactOn (267/1000) (167/625) := (join (join (join C85_0.exactCell C85_1.exactCell) (join C85_2.exactCell C85_3.exactCell)) (join (join C85_4.exactCell C85_5.exactCell) (join C85_6.exactCell C85_7.exactCell)))

namespace C86_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (167/625) (10689/40000) := lowCell ordered86 cert (by decide +kernel) (by decide +kernel)
end C86_0

namespace C86_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10689/40000) (1069/4000) := lowCell ordered86 cert (by decide +kernel) (by decide +kernel)
end C86_1

namespace C86_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1069/4000) (10691/40000) := lowCell ordered86 cert (by decide +kernel) (by decide +kernel)
end C86_2

namespace C86_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10691/40000) (2673/10000) := lowCell ordered86 cert (by decide +kernel) (by decide +kernel)
end C86_3

namespace C86_4
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2673/10000) (10693/40000) := lowCell ordered86 cert (by decide +kernel) (by decide +kernel)
end C86_4

namespace C86_5
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10693/40000) (5347/20000) := lowCell ordered86 cert (by decide +kernel) (by decide +kernel)
end C86_5

namespace C86_6
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5347/20000) (2139/8000) := lowCell ordered86 cert (by decide +kernel) (by decide +kernel)
end C86_6

namespace C86_7
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2139/8000) (1337/5000) := lowCell ordered86 cert (by decide +kernel) (by decide +kernel)
end C86_7

theorem band86 : ExactOn (167/625) (1337/5000) := (join (join (join C86_0.exactCell C86_1.exactCell) (join C86_2.exactCell C86_3.exactCell)) (join (join C86_4.exactCell C86_5.exactCell) (join C86_6.exactCell C86_7.exactCell)))

namespace C87_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1337/5000) (10697/40000) := lowCell ordered87 cert (by decide +kernel) (by decide +kernel)
end C87_0

namespace C87_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10697/40000) (5349/20000) := lowCell ordered87 cert (by decide +kernel) (by decide +kernel)
end C87_1

namespace C87_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5349/20000) (10699/40000) := lowCell ordered87 cert (by decide +kernel) (by decide +kernel)
end C87_2

namespace C87_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10699/40000) (107/400) := lowCell ordered87 cert (by decide +kernel) (by decide +kernel)
end C87_3

namespace C87_4
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (107/400) (10701/40000) := lowCell ordered87 cert (by decide +kernel) (by decide +kernel)
end C87_4

namespace C87_5
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10701/40000) (5351/20000) := lowCell ordered87 cert (by decide +kernel) (by decide +kernel)
end C87_5

namespace C87_6
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5351/20000) (10703/40000) := lowCell ordered87 cert (by decide +kernel) (by decide +kernel)
end C87_6

namespace C87_7
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10703/40000) (669/2500) := lowCell ordered87 cert (by decide +kernel) (by decide +kernel)
end C87_7

theorem band87 : ExactOn (1337/5000) (669/2500) := (join (join (join C87_0.exactCell C87_1.exactCell) (join C87_2.exactCell C87_3.exactCell)) (join (join C87_4.exactCell C87_5.exactCell) (join C87_6.exactCell C87_7.exactCell)))

namespace C88_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (669/2500) (2141/8000) := lowCell ordered88 cert (by decide +kernel) (by decide +kernel)
end C88_0

namespace C88_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2141/8000) (5353/20000) := lowCell ordered88 cert (by decide +kernel) (by decide +kernel)
end C88_1

namespace C88_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5353/20000) (10707/40000) := lowCell ordered88 cert (by decide +kernel) (by decide +kernel)
end C88_2

namespace C88_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10707/40000) (2677/10000) := lowCell ordered88 cert (by decide +kernel) (by decide +kernel)
end C88_3

namespace C88_4
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2677/10000) (10709/40000) := lowCell ordered88 cert (by decide +kernel) (by decide +kernel)
end C88_4

namespace C88_5
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10709/40000) (1071/4000) := lowCell ordered88 cert (by decide +kernel) (by decide +kernel)
end C88_5

namespace C88_6
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1071/4000) (10711/40000) := lowCell ordered88 cert (by decide +kernel) (by decide +kernel)
end C88_6

namespace C88_7
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10711/40000) (1339/5000) := lowCell ordered88 cert (by decide +kernel) (by decide +kernel)
end C88_7

theorem band88 : ExactOn (669/2500) (1339/5000) := (join (join (join C88_0.exactCell C88_1.exactCell) (join C88_2.exactCell C88_3.exactCell)) (join (join C88_4.exactCell C88_5.exactCell) (join C88_6.exactCell C88_7.exactCell)))

namespace C89_0
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (1339/5000) (10713/40000) := lowCell ordered89 cert (by decide +kernel) (by decide +kernel)
end C89_0

namespace C89_1
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10713/40000) (5357/20000) := lowCell ordered89 cert (by decide +kernel) (by decide +kernel)
end C89_1

namespace C89_2
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5357/20000) (2143/8000) := lowCell ordered89 cert (by decide +kernel) (by decide +kernel)
end C89_2

namespace C89_3
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2143/8000) (2679/10000) := lowCell ordered89 cert (by decide +kernel) (by decide +kernel)
end C89_3

namespace C89_4
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (2679/10000) (10717/40000) := lowCell ordered89 cert (by decide +kernel) (by decide +kernel)
end C89_4

namespace C89_5
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10717/40000) (5359/20000) := lowCell ordered89 cert (by decide +kernel) (by decide +kernel)
end C89_5

namespace C89_6
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (5359/20000) (10719/40000) := lowCell ordered89 cert (by decide +kernel) (by decide +kernel)
end C89_6

namespace C89_7
private def cert : LowGateRows.Row := ⟨row,gates,gateChecked,by s27_certificate,by s27_certificate⟩
theorem exactCell : ExactOn (10719/40000) (67/250) := lowCell ordered89 cert (by decide +kernel) (by decide +kernel)
end C89_7

theorem band89 : ExactOn (1339/5000) (67/250) := (join (join (join C89_0.exactCell C89_1.exactCell) (join C89_2.exactCell C89_3.exactCell)) (join (join C89_4.exactCell C89_5.exactCell) (join C89_6.exactCell C89_7.exactCell)))

theorem chunk80 : ExactOn (133/500) (67/250) := (join (join (join band80 band81) (join band82 (join band83 band84))) (join (join band85 band86) (join band87 (join band88 band89))))

end Bellman.SO2.S27.InteriorCells
