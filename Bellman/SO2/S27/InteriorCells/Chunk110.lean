import Bellman.SO2.S27.InteriorCells.ForceBlock110
import Bellman.SO2.S27.InteriorCells.ForceBlock115
import Bellman.SO2.S27.InteriorGates.Band110
import Bellman.SO2.S27.InteriorGates.Band111
import Bellman.SO2.S27.InteriorGates.Band112
import Bellman.SO2.S27.InteriorGates.Band113
import Bellman.SO2.S27.InteriorGates.Band114
import Bellman.SO2.S27.InteriorGates.Band115
import Bellman.SO2.S27.InteriorGates.Band116
import Bellman.SO2.S27.InteriorGates.Band117
import Bellman.SO2.S27.InteriorGates.Band118
import Bellman.SO2.S27.InteriorGates.Band119
import Bellman.SO2.S27.RefinementTables.T109
import Bellman.SO2.S27.RefinementTables.T117

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C110_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks109,reachable109,excChecked,by s27_certificate,by s27_certificate,covered109⟩
theorem exactCell : ExactOn (34/125) (2721/10000) := middleCell ordered110 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C110_0

namespace C110_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks109,reachable109,excChecked,by s27_certificate,by s27_certificate,covered109⟩
theorem exactCell : ExactOn (2721/10000) (1361/5000) := middleCell ordered110 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C110_1

theorem band110 : ExactOn (34/125) (1361/5000) := (join C110_0.exactCell C110_1.exactCell)

namespace C111_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks109,reachable109,excChecked,by s27_certificate,by s27_certificate,covered109⟩
theorem exactCell : ExactOn (1361/5000) (2723/10000) := middleCell ordered111 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C111_0

namespace C111_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks109,reachable109,excChecked,by s27_certificate,by s27_certificate,covered109⟩
theorem exactCell : ExactOn (2723/10000) (681/2500) := middleCell ordered111 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C111_1

theorem band111 : ExactOn (1361/5000) (681/2500) := (join C111_0.exactCell C111_1.exactCell)

namespace C112_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks109,reachable109,excChecked,by s27_certificate,by s27_certificate,covered109⟩
theorem exactCell : ExactOn (681/2500) (109/400) := middleCell ordered112 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C112_0

namespace C112_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks109,reachable109,excChecked,by s27_certificate,by s27_certificate,covered109⟩
theorem exactCell : ExactOn (109/400) (1363/5000) := middleCell ordered112 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C112_1

theorem band112 : ExactOn (681/2500) (1363/5000) := (join C112_0.exactCell C112_1.exactCell)

namespace C113_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks109,reachable109,excChecked,by s27_certificate,by s27_certificate,covered109⟩
theorem exactCell : ExactOn (1363/5000) (2727/10000) := middleCell ordered113 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C113_0

namespace C113_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks109,reachable109,excChecked,by s27_certificate,by s27_certificate,covered109⟩
theorem exactCell : ExactOn (2727/10000) (341/1250) := middleCell ordered113 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C113_1

theorem band113 : ExactOn (1363/5000) (341/1250) := (join C113_0.exactCell C113_1.exactCell)

namespace C114_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks109,reachable109,excChecked,by s27_certificate,by s27_certificate,covered109⟩
theorem exactCell : ExactOn (341/1250) (2729/10000) := middleCell ordered114 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C114_0

namespace C114_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks109,reachable109,excChecked,by s27_certificate,by s27_certificate,covered109⟩
theorem exactCell : ExactOn (2729/10000) (273/1000) := middleCell ordered114 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C114_1

theorem band114 : ExactOn (341/1250) (273/1000) := (join C114_0.exactCell C114_1.exactCell)

namespace C115_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks109,reachable109,excChecked,by s27_certificate,by s27_certificate,covered109⟩
theorem exactCell : ExactOn (273/1000) (2731/10000) := middleCell ordered115 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C115_0

namespace C115_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks109,reachable109,excChecked,by s27_certificate,by s27_certificate,covered109⟩
theorem exactCell : ExactOn (2731/10000) (683/2500) := middleCell ordered115 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C115_1

theorem band115 : ExactOn (273/1000) (683/2500) := (join C115_0.exactCell C115_1.exactCell)

namespace C116_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks109,reachable109,excChecked,by s27_certificate,by s27_certificate,covered109⟩
theorem exactCell : ExactOn (683/2500) (2733/10000) := middleCell ordered116 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C116_0

namespace C116_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks109,reachable109,excChecked,by s27_certificate,by s27_certificate,covered109⟩
theorem exactCell : ExactOn (2733/10000) (1367/5000) := middleCell ordered116 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C116_1

theorem band116 : ExactOn (683/2500) (1367/5000) := (join C116_0.exactCell C116_1.exactCell)

namespace C117_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks117,reachable117,excChecked,by s27_certificate,by s27_certificate,covered117⟩
theorem exactCell : ExactOn (1367/5000) (5469/20000) := middleCell ordered117 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C117_0

namespace C117_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks117,reachable117,excChecked,by s27_certificate,by s27_certificate,covered117⟩
theorem exactCell : ExactOn (5469/20000) (547/2000) := middleCell ordered117 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C117_1

namespace C117_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks117,reachable117,excChecked,by s27_certificate,by s27_certificate,covered117⟩
theorem exactCell : ExactOn (547/2000) (171/625) := middleCell ordered117 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C117_2

theorem band117 : ExactOn (1367/5000) (171/625) := (join C117_0.exactCell (join C117_1.exactCell C117_2.exactCell))

namespace C118_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks117,reachable117,excChecked,by s27_certificate,by s27_certificate,covered117⟩
theorem exactCell : ExactOn (171/625) (5473/20000) := middleCell ordered118 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C118_0

namespace C118_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks117,reachable117,excChecked,by s27_certificate,by s27_certificate,covered117⟩
theorem exactCell : ExactOn (5473/20000) (2737/10000) := middleCell ordered118 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C118_1

namespace C118_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks117,reachable117,excChecked,by s27_certificate,by s27_certificate,covered117⟩
theorem exactCell : ExactOn (2737/10000) (1369/5000) := middleCell ordered118 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C118_2

theorem band118 : ExactOn (171/625) (1369/5000) := (join C118_0.exactCell (join C118_1.exactCell C118_2.exactCell))

namespace C119_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks117,reachable117,excChecked,by s27_certificate,by s27_certificate,covered117⟩
theorem exactCell : ExactOn (1369/5000) (5477/20000) := middleCell ordered119 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C119_0

namespace C119_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks117,reachable117,excChecked,by s27_certificate,by s27_certificate,covered117⟩
theorem exactCell : ExactOn (5477/20000) (2739/10000) := middleCell ordered119 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C119_1

namespace C119_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks117,reachable117,excChecked,by s27_certificate,by s27_certificate,covered117⟩
theorem exactCell : ExactOn (2739/10000) (137/500) := middleCell ordered119 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C119_2

theorem band119 : ExactOn (1369/5000) (137/500) := (join C119_0.exactCell (join C119_1.exactCell C119_2.exactCell))

theorem chunk110 : ExactOn (34/125) (137/500) := (join (join (join band110 band111) (join band112 (join band113 band114))) (join (join band115 band116) (join band117 (join band118 band119))))

end Bellman.SO2.S27.InteriorCells
