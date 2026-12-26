import Bellman.SO2.S27.InteriorCells.ForceBlock140
import Bellman.SO2.S27.InteriorCells.ForceBlock145
import Bellman.SO2.S27.InteriorGates.Band140
import Bellman.SO2.S27.InteriorGates.Band141
import Bellman.SO2.S27.InteriorGates.Band142
import Bellman.SO2.S27.InteriorGates.Band143
import Bellman.SO2.S27.InteriorGates.Band144
import Bellman.SO2.S27.InteriorGates.Band145
import Bellman.SO2.S27.InteriorGates.Band146
import Bellman.SO2.S27.InteriorGates.Band147
import Bellman.SO2.S27.InteriorGates.Band148
import Bellman.SO2.S27.InteriorGates.Band149
import Bellman.SO2.S27.RefinementTables.T139
import Bellman.SO2.S27.RefinementTables.T141
import Bellman.SO2.S27.RefinementTables.T142
import Bellman.SO2.S27.RefinementTables.T143
import Bellman.SO2.S27.RefinementTables.T144
import Bellman.SO2.S27.RefinementTables.T148

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C140_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks139,reachable139,excChecked,by s27_certificate,by s27_certificate,covered139⟩
theorem exactCell : ExactOn (139/500) (5561/20000) := middleCell ordered140 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C140_0

namespace C140_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks139,reachable139,excChecked,by s27_certificate,by s27_certificate,covered139⟩
theorem exactCell : ExactOn (5561/20000) (2781/10000) := middleCell ordered140 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C140_1

namespace C140_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks139,reachable139,excChecked,by s27_certificate,by s27_certificate,covered139⟩
theorem exactCell : ExactOn (2781/10000) (5563/20000) := middleCell ordered140 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C140_2

namespace C140_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks139,reachable139,excChecked,by s27_certificate,by s27_certificate,covered139⟩
theorem exactCell : ExactOn (5563/20000) (1391/5000) := middleCell ordered140 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C140_3

theorem band140 : ExactOn (139/500) (1391/5000) := (join (join C140_0.exactCell C140_1.exactCell) (join C140_2.exactCell C140_3.exactCell))

namespace C141_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks141,reachable141,excChecked,by s27_certificate,by s27_certificate,covered141⟩
theorem exactCell : ExactOn (1391/5000) (1113/4000) := middleCell ordered141 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C141_0

namespace C141_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks141,reachable141,excChecked,by s27_certificate,by s27_certificate,covered141⟩
theorem exactCell : ExactOn (1113/4000) (2783/10000) := middleCell ordered141 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C141_1

namespace C141_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks141,reachable141,excChecked,by s27_certificate,by s27_certificate,covered141⟩
theorem exactCell : ExactOn (2783/10000) (5567/20000) := middleCell ordered141 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C141_2

namespace C141_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks141,reachable141,excChecked,by s27_certificate,by s27_certificate,covered141⟩
theorem exactCell : ExactOn (5567/20000) (174/625) := middleCell ordered141 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C141_3

theorem band141 : ExactOn (1391/5000) (174/625) := (join (join C141_0.exactCell C141_1.exactCell) (join C141_2.exactCell C141_3.exactCell))

namespace C142_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks142,reachable142,excChecked,by s27_certificate,by s27_certificate,covered142⟩
theorem exactCell : ExactOn (174/625) (5569/20000) := middleCell ordered142 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C142_0

namespace C142_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks142,reachable142,excChecked,by s27_certificate,by s27_certificate,covered142⟩
theorem exactCell : ExactOn (5569/20000) (557/2000) := middleCell ordered142 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C142_1

namespace C142_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks142,reachable142,excChecked,by s27_certificate,by s27_certificate,covered142⟩
theorem exactCell : ExactOn (557/2000) (5571/20000) := middleCell ordered142 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C142_2

namespace C142_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks142,reachable142,excChecked,by s27_certificate,by s27_certificate,covered142⟩
theorem exactCell : ExactOn (5571/20000) (1393/5000) := middleCell ordered142 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C142_3

theorem band142 : ExactOn (174/625) (1393/5000) := (join (join C142_0.exactCell C142_1.exactCell) (join C142_2.exactCell C142_3.exactCell))

namespace C143_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks143,reachable143,excChecked,by s27_certificate,by s27_certificate,covered143⟩
theorem exactCell : ExactOn (1393/5000) (5573/20000) := middleCell ordered143 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C143_0

namespace C143_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks143,reachable143,excChecked,by s27_certificate,by s27_certificate,covered143⟩
theorem exactCell : ExactOn (5573/20000) (2787/10000) := middleCell ordered143 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C143_1

namespace C143_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks143,reachable143,excChecked,by s27_certificate,by s27_certificate,covered143⟩
theorem exactCell : ExactOn (2787/10000) (223/800) := middleCell ordered143 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C143_2

namespace C143_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks143,reachable143,excChecked,by s27_certificate,by s27_certificate,covered143⟩
theorem exactCell : ExactOn (223/800) (697/2500) := middleCell ordered143 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C143_3

theorem band143 : ExactOn (1393/5000) (697/2500) := (join (join C143_0.exactCell C143_1.exactCell) (join C143_2.exactCell C143_3.exactCell))

namespace C144_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks144,reachable144,excChecked,by s27_certificate,by s27_certificate,covered144⟩
theorem exactCell : ExactOn (697/2500) (5577/20000) := middleCell ordered144 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C144_0

namespace C144_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks144,reachable144,excChecked,by s27_certificate,by s27_certificate,covered144⟩
theorem exactCell : ExactOn (5577/20000) (2789/10000) := middleCell ordered144 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C144_1

namespace C144_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks144,reachable144,excChecked,by s27_certificate,by s27_certificate,covered144⟩
theorem exactCell : ExactOn (2789/10000) (5579/20000) := middleCell ordered144 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C144_2

namespace C144_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks144,reachable144,excChecked,by s27_certificate,by s27_certificate,covered144⟩
theorem exactCell : ExactOn (5579/20000) (279/1000) := middleCell ordered144 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C144_3

theorem band144 : ExactOn (697/2500) (279/1000) := (join (join C144_0.exactCell C144_1.exactCell) (join C144_2.exactCell C144_3.exactCell))

namespace C145_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks144,reachable144,excChecked,by s27_certificate,by s27_certificate,covered144⟩
theorem exactCell : ExactOn (279/1000) (5581/20000) := middleCell ordered145 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C145_0

namespace C145_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks144,reachable144,excChecked,by s27_certificate,by s27_certificate,covered144⟩
theorem exactCell : ExactOn (5581/20000) (2791/10000) := middleCell ordered145 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C145_1

namespace C145_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks144,reachable144,excChecked,by s27_certificate,by s27_certificate,covered144⟩
theorem exactCell : ExactOn (2791/10000) (5583/20000) := middleCell ordered145 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C145_2

namespace C145_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks144,reachable144,excChecked,by s27_certificate,by s27_certificate,covered144⟩
theorem exactCell : ExactOn (5583/20000) (349/1250) := middleCell ordered145 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C145_3

theorem band145 : ExactOn (279/1000) (349/1250) := (join (join C145_0.exactCell C145_1.exactCell) (join C145_2.exactCell C145_3.exactCell))

namespace C146_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks144,reachable144,excChecked,by s27_certificate,by s27_certificate,covered144⟩
theorem exactCell : ExactOn (349/1250) (1117/4000) := middleCell ordered146 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C146_0

namespace C146_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks144,reachable144,excChecked,by s27_certificate,by s27_certificate,covered144⟩
theorem exactCell : ExactOn (1117/4000) (2793/10000) := middleCell ordered146 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C146_1

namespace C146_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks144,reachable144,excChecked,by s27_certificate,by s27_certificate,covered144⟩
theorem exactCell : ExactOn (2793/10000) (5587/20000) := middleCell ordered146 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C146_2

namespace C146_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks144,reachable144,excChecked,by s27_certificate,by s27_certificate,covered144⟩
theorem exactCell : ExactOn (5587/20000) (1397/5000) := middleCell ordered146 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C146_3

theorem band146 : ExactOn (349/1250) (1397/5000) := (join (join C146_0.exactCell C146_1.exactCell) (join C146_2.exactCell C146_3.exactCell))

namespace C147_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks144,reachable144,excChecked,by s27_certificate,by s27_certificate,covered144⟩
theorem exactCell : ExactOn (1397/5000) (5589/20000) := middleCell ordered147 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C147_0

namespace C147_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks144,reachable144,excChecked,by s27_certificate,by s27_certificate,covered144⟩
theorem exactCell : ExactOn (5589/20000) (559/2000) := middleCell ordered147 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C147_1

namespace C147_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks144,reachable144,excChecked,by s27_certificate,by s27_certificate,covered144⟩
theorem exactCell : ExactOn (559/2000) (5591/20000) := middleCell ordered147 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C147_2

namespace C147_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks144,reachable144,excChecked,by s27_certificate,by s27_certificate,covered144⟩
theorem exactCell : ExactOn (5591/20000) (699/2500) := middleCell ordered147 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C147_3

theorem band147 : ExactOn (1397/5000) (699/2500) := (join (join C147_0.exactCell C147_1.exactCell) (join C147_2.exactCell C147_3.exactCell))

namespace C148_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks148,reachable148,excChecked,by s27_certificate,by s27_certificate,covered148⟩
theorem exactCell : ExactOn (699/2500) (5593/20000) := middleCell ordered148 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C148_0

namespace C148_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks148,reachable148,excChecked,by s27_certificate,by s27_certificate,covered148⟩
theorem exactCell : ExactOn (5593/20000) (2797/10000) := middleCell ordered148 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C148_1

namespace C148_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks148,reachable148,excChecked,by s27_certificate,by s27_certificate,covered148⟩
theorem exactCell : ExactOn (2797/10000) (1119/4000) := middleCell ordered148 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C148_2

namespace C148_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks148,reachable148,excChecked,by s27_certificate,by s27_certificate,covered148⟩
theorem exactCell : ExactOn (1119/4000) (1399/5000) := middleCell ordered148 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C148_3

theorem band148 : ExactOn (699/2500) (1399/5000) := (join (join C148_0.exactCell C148_1.exactCell) (join C148_2.exactCell C148_3.exactCell))

namespace C149_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks148,reachable148,excChecked,by s27_certificate,by s27_certificate,covered148⟩
theorem exactCell : ExactOn (1399/5000) (5597/20000) := middleCell ordered149 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C149_0

namespace C149_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks148,reachable148,excChecked,by s27_certificate,by s27_certificate,covered148⟩
theorem exactCell : ExactOn (5597/20000) (2799/10000) := middleCell ordered149 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C149_1

namespace C149_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks148,reachable148,excChecked,by s27_certificate,by s27_certificate,covered148⟩
theorem exactCell : ExactOn (2799/10000) (5599/20000) := middleCell ordered149 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C149_2

namespace C149_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks148,reachable148,excChecked,by s27_certificate,by s27_certificate,covered148⟩
theorem exactCell : ExactOn (5599/20000) (7/25) := middleCell ordered149 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C149_3

theorem band149 : ExactOn (1399/5000) (7/25) := (join (join C149_0.exactCell C149_1.exactCell) (join C149_2.exactCell C149_3.exactCell))

theorem chunk140 : ExactOn (139/500) (7/25) := (join (join (join band140 band141) (join band142 (join band143 band144))) (join (join band145 band146) (join band147 (join band148 band149))))

end Bellman.SO2.S27.InteriorCells
