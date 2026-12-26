import Bellman.SO2.S27.InteriorCells.ForceBlock120
import Bellman.SO2.S27.InteriorCells.ForceBlock125
import Bellman.SO2.S27.InteriorGates.Band120
import Bellman.SO2.S27.InteriorGates.Band121
import Bellman.SO2.S27.InteriorGates.Band122
import Bellman.SO2.S27.InteriorGates.Band123
import Bellman.SO2.S27.InteriorGates.Band124
import Bellman.SO2.S27.InteriorGates.Band125
import Bellman.SO2.S27.InteriorGates.Band126
import Bellman.SO2.S27.InteriorGates.Band127
import Bellman.SO2.S27.InteriorGates.Band128
import Bellman.SO2.S27.InteriorGates.Band129
import Bellman.SO2.S27.RefinementTables.T120
import Bellman.SO2.S27.RefinementTables.T124
import Bellman.SO2.S27.RefinementTables.T126

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C120_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks120,reachable120,excChecked,by s27_certificate,by s27_certificate,covered120⟩
theorem exactCell : ExactOn (137/500) (5481/20000) := middleCell ordered120 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C120_0

namespace C120_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks120,reachable120,excChecked,by s27_certificate,by s27_certificate,covered120⟩
theorem exactCell : ExactOn (5481/20000) (2741/10000) := middleCell ordered120 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C120_1

namespace C120_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks120,reachable120,excChecked,by s27_certificate,by s27_certificate,covered120⟩
theorem exactCell : ExactOn (2741/10000) (1371/5000) := middleCell ordered120 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C120_2

theorem band120 : ExactOn (137/500) (1371/5000) := (join C120_0.exactCell (join C120_1.exactCell C120_2.exactCell))

namespace C121_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks120,reachable120,excChecked,by s27_certificate,by s27_certificate,covered120⟩
theorem exactCell : ExactOn (1371/5000) (1097/4000) := middleCell ordered121 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C121_0

namespace C121_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks120,reachable120,excChecked,by s27_certificate,by s27_certificate,covered120⟩
theorem exactCell : ExactOn (1097/4000) (2743/10000) := middleCell ordered121 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C121_1

namespace C121_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks120,reachable120,excChecked,by s27_certificate,by s27_certificate,covered120⟩
theorem exactCell : ExactOn (2743/10000) (5487/20000) := middleCell ordered121 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C121_2

namespace C121_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks120,reachable120,excChecked,by s27_certificate,by s27_certificate,covered120⟩
theorem exactCell : ExactOn (5487/20000) (343/1250) := middleCell ordered121 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C121_3

theorem band121 : ExactOn (1371/5000) (343/1250) := (join (join C121_0.exactCell C121_1.exactCell) (join C121_2.exactCell C121_3.exactCell))

namespace C122_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks120,reachable120,excChecked,by s27_certificate,by s27_certificate,covered120⟩
theorem exactCell : ExactOn (343/1250) (5489/20000) := middleCell ordered122 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C122_0

namespace C122_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks120,reachable120,excChecked,by s27_certificate,by s27_certificate,covered120⟩
theorem exactCell : ExactOn (5489/20000) (549/2000) := middleCell ordered122 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C122_1

namespace C122_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks120,reachable120,excChecked,by s27_certificate,by s27_certificate,covered120⟩
theorem exactCell : ExactOn (549/2000) (5491/20000) := middleCell ordered122 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C122_2

namespace C122_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks120,reachable120,excChecked,by s27_certificate,by s27_certificate,covered120⟩
theorem exactCell : ExactOn (5491/20000) (1373/5000) := middleCell ordered122 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C122_3

theorem band122 : ExactOn (343/1250) (1373/5000) := (join (join C122_0.exactCell C122_1.exactCell) (join C122_2.exactCell C122_3.exactCell))

namespace C123_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks120,reachable120,excChecked,by s27_certificate,by s27_certificate,covered120⟩
theorem exactCell : ExactOn (1373/5000) (5493/20000) := middleCell ordered123 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C123_0

namespace C123_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks120,reachable120,excChecked,by s27_certificate,by s27_certificate,covered120⟩
theorem exactCell : ExactOn (5493/20000) (2747/10000) := middleCell ordered123 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C123_1

namespace C123_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks120,reachable120,excChecked,by s27_certificate,by s27_certificate,covered120⟩
theorem exactCell : ExactOn (2747/10000) (1099/4000) := middleCell ordered123 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C123_2

namespace C123_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks120,reachable120,excChecked,by s27_certificate,by s27_certificate,covered120⟩
theorem exactCell : ExactOn (1099/4000) (687/2500) := middleCell ordered123 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C123_3

theorem band123 : ExactOn (1373/5000) (687/2500) := (join (join C123_0.exactCell C123_1.exactCell) (join C123_2.exactCell C123_3.exactCell))

namespace C124_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks124,reachable124,excChecked,by s27_certificate,by s27_certificate,covered124⟩
theorem exactCell : ExactOn (687/2500) (5497/20000) := middleCell ordered124 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C124_0

namespace C124_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks124,reachable124,excChecked,by s27_certificate,by s27_certificate,covered124⟩
theorem exactCell : ExactOn (5497/20000) (2749/10000) := middleCell ordered124 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C124_1

namespace C124_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks124,reachable124,excChecked,by s27_certificate,by s27_certificate,covered124⟩
theorem exactCell : ExactOn (2749/10000) (5499/20000) := middleCell ordered124 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C124_2

namespace C124_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks124,reachable124,excChecked,by s27_certificate,by s27_certificate,covered124⟩
theorem exactCell : ExactOn (5499/20000) (11/40) := middleCell ordered124 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C124_3

theorem band124 : ExactOn (687/2500) (11/40) := (join (join C124_0.exactCell C124_1.exactCell) (join C124_2.exactCell C124_3.exactCell))

namespace C125_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks124,reachable124,excChecked,by s27_certificate,by s27_certificate,covered124⟩
theorem exactCell : ExactOn (11/40) (5501/20000) := middleCell ordered125 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C125_0

namespace C125_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks124,reachable124,excChecked,by s27_certificate,by s27_certificate,covered124⟩
theorem exactCell : ExactOn (5501/20000) (2751/10000) := middleCell ordered125 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C125_1

namespace C125_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks124,reachable124,excChecked,by s27_certificate,by s27_certificate,covered124⟩
theorem exactCell : ExactOn (2751/10000) (5503/20000) := middleCell ordered125 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C125_2

namespace C125_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks124,reachable124,excChecked,by s27_certificate,by s27_certificate,covered124⟩
theorem exactCell : ExactOn (5503/20000) (172/625) := middleCell ordered125 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C125_3

theorem band125 : ExactOn (11/40) (172/625) := (join (join C125_0.exactCell C125_1.exactCell) (join C125_2.exactCell C125_3.exactCell))

namespace C126_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (172/625) (1101/4000) := middleCell ordered126 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C126_0

namespace C126_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (1101/4000) (2753/10000) := middleCell ordered126 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C126_1

namespace C126_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (2753/10000) (5507/20000) := middleCell ordered126 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C126_2

namespace C126_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (5507/20000) (1377/5000) := middleCell ordered126 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C126_3

theorem band126 : ExactOn (172/625) (1377/5000) := (join (join C126_0.exactCell C126_1.exactCell) (join C126_2.exactCell C126_3.exactCell))

namespace C127_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (1377/5000) (5509/20000) := middleCell ordered127 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C127_0

namespace C127_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (5509/20000) (551/2000) := middleCell ordered127 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C127_1

namespace C127_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (551/2000) (5511/20000) := middleCell ordered127 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C127_2

namespace C127_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (5511/20000) (689/2500) := middleCell ordered127 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C127_3

theorem band127 : ExactOn (1377/5000) (689/2500) := (join (join C127_0.exactCell C127_1.exactCell) (join C127_2.exactCell C127_3.exactCell))

namespace C128_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (689/2500) (5513/20000) := middleCell ordered128 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C128_0

namespace C128_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (5513/20000) (2757/10000) := middleCell ordered128 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C128_1

namespace C128_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (2757/10000) (1103/4000) := middleCell ordered128 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C128_2

namespace C128_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (1103/4000) (1379/5000) := middleCell ordered128 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C128_3

theorem band128 : ExactOn (689/2500) (1379/5000) := (join (join C128_0.exactCell C128_1.exactCell) (join C128_2.exactCell C128_3.exactCell))

namespace C129_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (1379/5000) (5517/20000) := middleCell ordered129 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C129_0

namespace C129_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (5517/20000) (2759/10000) := middleCell ordered129 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C129_1

namespace C129_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (2759/10000) (5519/20000) := middleCell ordered129 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C129_2

namespace C129_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (5519/20000) (69/250) := middleCell ordered129 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C129_3

theorem band129 : ExactOn (1379/5000) (69/250) := (join (join C129_0.exactCell C129_1.exactCell) (join C129_2.exactCell C129_3.exactCell))

theorem chunk120 : ExactOn (137/500) (69/250) := (join (join (join band120 band121) (join band122 (join band123 band124))) (join (join band125 band126) (join band127 (join band128 band129))))

end Bellman.SO2.S27.InteriorCells
