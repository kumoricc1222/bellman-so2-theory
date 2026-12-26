import Bellman.SO2.S27.InteriorCells.ForceBlock100
import Bellman.SO2.S27.InteriorCells.ForceBlock105
import Bellman.SO2.S27.InteriorGates.Band100
import Bellman.SO2.S27.InteriorGates.Band101
import Bellman.SO2.S27.InteriorGates.Band102
import Bellman.SO2.S27.InteriorGates.Band103
import Bellman.SO2.S27.InteriorGates.Band104
import Bellman.SO2.S27.InteriorGates.Band105
import Bellman.SO2.S27.InteriorGates.Band106
import Bellman.SO2.S27.InteriorGates.Band107
import Bellman.SO2.S27.InteriorGates.Band108
import Bellman.SO2.S27.InteriorGates.Band109
import Bellman.SO2.S27.RefinementTables.T104
import Bellman.SO2.S27.RefinementTables.T106
import Bellman.SO2.S27.RefinementTables.T107
import Bellman.SO2.S27.RefinementTables.T108
import Bellman.SO2.S27.RefinementTables.T109
import Bellman.SO2.S27.RefinementTables.T96

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C100_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks96,reachable96,excChecked,by s27_certificate,by s27_certificate,covered96⟩
theorem exactCell : ExactOn (27/100) (2701/10000) := middleCell ordered100 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C100_0

namespace C100_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks96,reachable96,excChecked,by s27_certificate,by s27_certificate,covered96⟩
theorem exactCell : ExactOn (2701/10000) (1351/5000) := middleCell ordered100 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C100_1

theorem band100 : ExactOn (27/100) (1351/5000) := (join C100_0.exactCell C100_1.exactCell)

namespace C101_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks96,reachable96,excChecked,by s27_certificate,by s27_certificate,covered96⟩
theorem exactCell : ExactOn (1351/5000) (2703/10000) := middleCell ordered101 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C101_0

namespace C101_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks96,reachable96,excChecked,by s27_certificate,by s27_certificate,covered96⟩
theorem exactCell : ExactOn (2703/10000) (169/625) := middleCell ordered101 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C101_1

theorem band101 : ExactOn (1351/5000) (169/625) := (join C101_0.exactCell C101_1.exactCell)

namespace C102_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks96,reachable96,excChecked,by s27_certificate,by s27_certificate,covered96⟩
theorem exactCell : ExactOn (169/625) (541/2000) := middleCell ordered102 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C102_0

namespace C102_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks96,reachable96,excChecked,by s27_certificate,by s27_certificate,covered96⟩
theorem exactCell : ExactOn (541/2000) (1353/5000) := middleCell ordered102 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C102_1

theorem band102 : ExactOn (169/625) (1353/5000) := (join C102_0.exactCell C102_1.exactCell)

namespace C103_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks96,reachable96,excChecked,by s27_certificate,by s27_certificate,covered96⟩
theorem exactCell : ExactOn (1353/5000) (2707/10000) := middleCell ordered103 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C103_0

namespace C103_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks96,reachable96,excChecked,by s27_certificate,by s27_certificate,covered96⟩
theorem exactCell : ExactOn (2707/10000) (677/2500) := middleCell ordered103 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C103_1

theorem band103 : ExactOn (1353/5000) (677/2500) := (join C103_0.exactCell C103_1.exactCell)

namespace C104_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks104,reachable104,excChecked,by s27_certificate,by s27_certificate,covered104⟩
theorem exactCell : ExactOn (677/2500) (2709/10000) := middleCell ordered104 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C104_0

namespace C104_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks104,reachable104,excChecked,by s27_certificate,by s27_certificate,covered104⟩
theorem exactCell : ExactOn (2709/10000) (271/1000) := middleCell ordered104 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C104_1

theorem band104 : ExactOn (677/2500) (271/1000) := (join C104_0.exactCell C104_1.exactCell)

namespace C105_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks104,reachable104,excChecked,by s27_certificate,by s27_certificate,covered104⟩
theorem exactCell : ExactOn (271/1000) (2711/10000) := middleCell ordered105 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C105_0

namespace C105_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks104,reachable104,excChecked,by s27_certificate,by s27_certificate,covered104⟩
theorem exactCell : ExactOn (2711/10000) (339/1250) := middleCell ordered105 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C105_1

theorem band105 : ExactOn (271/1000) (339/1250) := (join C105_0.exactCell C105_1.exactCell)

namespace C106_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks106,reachable106,excChecked,by s27_certificate,by s27_certificate,covered106⟩
theorem exactCell : ExactOn (339/1250) (2713/10000) := middleCell ordered106 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C106_0

namespace C106_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks106,reachable106,excChecked,by s27_certificate,by s27_certificate,covered106⟩
theorem exactCell : ExactOn (2713/10000) (1357/5000) := middleCell ordered106 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C106_1

theorem band106 : ExactOn (339/1250) (1357/5000) := (join C106_0.exactCell C106_1.exactCell)

namespace C107_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks107,reachable107,excChecked,by s27_certificate,by s27_certificate,covered107⟩
theorem exactCell : ExactOn (1357/5000) (543/2000) := middleCell ordered107 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C107_0

namespace C107_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks107,reachable107,excChecked,by s27_certificate,by s27_certificate,covered107⟩
theorem exactCell : ExactOn (543/2000) (679/2500) := middleCell ordered107 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C107_1

theorem band107 : ExactOn (1357/5000) (679/2500) := (join C107_0.exactCell C107_1.exactCell)

namespace C108_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks108,reachable108,excChecked,by s27_certificate,by s27_certificate,covered108⟩
theorem exactCell : ExactOn (679/2500) (2717/10000) := middleCell ordered108 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C108_0

namespace C108_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks108,reachable108,excChecked,by s27_certificate,by s27_certificate,covered108⟩
theorem exactCell : ExactOn (2717/10000) (1359/5000) := middleCell ordered108 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C108_1

theorem band108 : ExactOn (679/2500) (1359/5000) := (join C108_0.exactCell C108_1.exactCell)

namespace C109_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks109,reachable109,excChecked,by s27_certificate,by s27_certificate,covered109⟩
theorem exactCell : ExactOn (1359/5000) (2719/10000) := middleCell ordered109 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C109_0

namespace C109_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks109,reachable109,excChecked,by s27_certificate,by s27_certificate,covered109⟩
theorem exactCell : ExactOn (2719/10000) (34/125) := middleCell ordered109 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C109_1

theorem band109 : ExactOn (1359/5000) (34/125) := (join C109_0.exactCell C109_1.exactCell)

theorem chunk100 : ExactOn (27/100) (34/125) := (join (join (join band100 band101) (join band102 (join band103 band104))) (join (join band105 band106) (join band107 (join band108 band109))))

end Bellman.SO2.S27.InteriorCells
