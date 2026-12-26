import Bellman.SO2.S27.InteriorCells.ForceBlock90
import Bellman.SO2.S27.InteriorCells.ForceBlock95
import Bellman.SO2.S27.InteriorGates.Band90
import Bellman.SO2.S27.InteriorGates.Band91
import Bellman.SO2.S27.InteriorGates.Band92
import Bellman.SO2.S27.InteriorGates.Band93
import Bellman.SO2.S27.InteriorGates.Band94
import Bellman.SO2.S27.InteriorGates.Band95
import Bellman.SO2.S27.InteriorGates.Band96
import Bellman.SO2.S27.InteriorGates.Band97
import Bellman.SO2.S27.InteriorGates.Band98
import Bellman.SO2.S27.InteriorGates.Band99
import Bellman.SO2.S27.RefinementTables.T90
import Bellman.SO2.S27.RefinementTables.T92
import Bellman.SO2.S27.RefinementTables.T96

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C90_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks90,reachable90,excChecked,by s27_certificate,by s27_certificate,covered90⟩
theorem exactCell : ExactOn (67/250) (2681/10000) := middleCell ordered90 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C90_0

namespace C90_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks90,reachable90,excChecked,by s27_certificate,by s27_certificate,covered90⟩
theorem exactCell : ExactOn (2681/10000) (1341/5000) := middleCell ordered90 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C90_1

theorem band90 : ExactOn (67/250) (1341/5000) := (join C90_0.exactCell C90_1.exactCell)

namespace C91_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks90,reachable90,excChecked,by s27_certificate,by s27_certificate,covered90⟩
theorem exactCell : ExactOn (1341/5000) (2683/10000) := middleCell ordered91 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C91_0

namespace C91_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks90,reachable90,excChecked,by s27_certificate,by s27_certificate,covered90⟩
theorem exactCell : ExactOn (2683/10000) (671/2500) := middleCell ordered91 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C91_1

theorem band91 : ExactOn (1341/5000) (671/2500) := (join C91_0.exactCell C91_1.exactCell)

namespace C92_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks92,reachable92,excChecked,by s27_certificate,by s27_certificate,covered92⟩
theorem exactCell : ExactOn (671/2500) (537/2000) := middleCell ordered92 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C92_0

namespace C92_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks92,reachable92,excChecked,by s27_certificate,by s27_certificate,covered92⟩
theorem exactCell : ExactOn (537/2000) (1343/5000) := middleCell ordered92 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C92_1

theorem band92 : ExactOn (671/2500) (1343/5000) := (join C92_0.exactCell C92_1.exactCell)

namespace C93_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks92,reachable92,excChecked,by s27_certificate,by s27_certificate,covered92⟩
theorem exactCell : ExactOn (1343/5000) (2687/10000) := middleCell ordered93 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C93_0

namespace C93_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks92,reachable92,excChecked,by s27_certificate,by s27_certificate,covered92⟩
theorem exactCell : ExactOn (2687/10000) (168/625) := middleCell ordered93 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C93_1

theorem band93 : ExactOn (1343/5000) (168/625) := (join C93_0.exactCell C93_1.exactCell)

namespace C94_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks92,reachable92,excChecked,by s27_certificate,by s27_certificate,covered92⟩
theorem exactCell : ExactOn (168/625) (2689/10000) := middleCell ordered94 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C94_0

namespace C94_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks92,reachable92,excChecked,by s27_certificate,by s27_certificate,covered92⟩
theorem exactCell : ExactOn (2689/10000) (269/1000) := middleCell ordered94 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C94_1

theorem band94 : ExactOn (168/625) (269/1000) := (join C94_0.exactCell C94_1.exactCell)

namespace C95_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks92,reachable92,excChecked,by s27_certificate,by s27_certificate,covered92⟩
theorem exactCell : ExactOn (269/1000) (2691/10000) := middleCell ordered95 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C95_0

namespace C95_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks92,reachable92,excChecked,by s27_certificate,by s27_certificate,covered92⟩
theorem exactCell : ExactOn (2691/10000) (673/2500) := middleCell ordered95 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C95_1

theorem band95 : ExactOn (269/1000) (673/2500) := (join C95_0.exactCell C95_1.exactCell)

namespace C96_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks96,reachable96,excChecked,by s27_certificate,by s27_certificate,covered96⟩
theorem exactCell : ExactOn (673/2500) (2693/10000) := middleCell ordered96 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C96_0

namespace C96_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks96,reachable96,excChecked,by s27_certificate,by s27_certificate,covered96⟩
theorem exactCell : ExactOn (2693/10000) (1347/5000) := middleCell ordered96 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C96_1

theorem band96 : ExactOn (673/2500) (1347/5000) := (join C96_0.exactCell C96_1.exactCell)

namespace C97_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks96,reachable96,excChecked,by s27_certificate,by s27_certificate,covered96⟩
theorem exactCell : ExactOn (1347/5000) (539/2000) := middleCell ordered97 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C97_0

namespace C97_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks96,reachable96,excChecked,by s27_certificate,by s27_certificate,covered96⟩
theorem exactCell : ExactOn (539/2000) (337/1250) := middleCell ordered97 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C97_1

theorem band97 : ExactOn (1347/5000) (337/1250) := (join C97_0.exactCell C97_1.exactCell)

namespace C98_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks96,reachable96,excChecked,by s27_certificate,by s27_certificate,covered96⟩
theorem exactCell : ExactOn (337/1250) (2697/10000) := middleCell ordered98 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C98_0

namespace C98_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks96,reachable96,excChecked,by s27_certificate,by s27_certificate,covered96⟩
theorem exactCell : ExactOn (2697/10000) (1349/5000) := middleCell ordered98 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C98_1

theorem band98 : ExactOn (337/1250) (1349/5000) := (join C98_0.exactCell C98_1.exactCell)

namespace C99_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks96,reachable96,excChecked,by s27_certificate,by s27_certificate,covered96⟩
theorem exactCell : ExactOn (1349/5000) (2699/10000) := middleCell ordered99 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C99_0

namespace C99_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks96,reachable96,excChecked,by s27_certificate,by s27_certificate,covered96⟩
theorem exactCell : ExactOn (2699/10000) (27/100) := middleCell ordered99 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C99_1

theorem band99 : ExactOn (1349/5000) (27/100) := (join C99_0.exactCell C99_1.exactCell)

theorem chunk90 : ExactOn (67/250) (27/100) := (join (join (join band90 band91) (join band92 (join band93 band94))) (join (join band95 band96) (join band97 (join band98 band99))))

end Bellman.SO2.S27.InteriorCells
