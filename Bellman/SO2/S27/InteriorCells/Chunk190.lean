import Bellman.SO2.S27.InteriorCells.ForceBlock185
import Bellman.SO2.S27.InteriorCells.ForceBlock190
import Bellman.SO2.S27.InteriorCells.ForceBlock195
import Bellman.SO2.S27.InteriorGates.Band190
import Bellman.SO2.S27.InteriorGates.Band191
import Bellman.SO2.S27.InteriorGates.Band192
import Bellman.SO2.S27.InteriorGates.Band193
import Bellman.SO2.S27.InteriorGates.Band194
import Bellman.SO2.S27.InteriorGates.Band195
import Bellman.SO2.S27.InteriorGates.Band196
import Bellman.SO2.S27.InteriorGates.Band197
import Bellman.SO2.S27.InteriorGates.Band198
import Bellman.SO2.S27.InteriorGates.Band199
import Bellman.SO2.S27.RefinementTables.T190
import Bellman.SO2.S27.RefinementTables.T193
import Bellman.SO2.S27.RefinementTables.T198

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C190_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks190,reachable190,excChecked,by s27_certificate,by s27_certificate,covered190⟩
theorem exactCell : ExactOn (1439/5000) (36/125) := middleCell ordered189 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero189)
end C190_0

theorem band190 : ExactOn (1439/5000) (36/125) := C190_0.exactCell

namespace C191_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks190,reachable190,excChecked,by s27_certificate,by s27_certificate,covered190⟩
theorem exactCell : ExactOn (36/125) (1441/5000) := middleCell ordered190 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero190)
end C191_0

theorem band191 : ExactOn (36/125) (1441/5000) := C191_0.exactCell

namespace C192_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks190,reachable190,excChecked,by s27_certificate,by s27_certificate,covered190⟩
theorem exactCell : ExactOn (1441/5000) (721/2500) := middleCell ordered191 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero191)
end C192_0

theorem band192 : ExactOn (1441/5000) (721/2500) := C192_0.exactCell

namespace C193_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks193,reachable193,excChecked,by s27_certificate,by s27_certificate,covered193⟩
theorem exactCell : ExactOn (721/2500) (1443/5000) := middleCell ordered192 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero192)
end C193_0

theorem band193 : ExactOn (721/2500) (1443/5000) := C193_0.exactCell

namespace C194_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks193,reachable193,excChecked,by s27_certificate,by s27_certificate,covered193⟩
theorem exactCell : ExactOn (1443/5000) (361/1250) := middleCell ordered193 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero193)
end C194_0

theorem band194 : ExactOn (1443/5000) (361/1250) := C194_0.exactCell

namespace C195_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks193,reachable193,excChecked,by s27_certificate,by s27_certificate,covered193⟩
theorem exactCell : ExactOn (361/1250) (289/1000) := middleCell ordered194 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero194)
end C195_0

theorem band195 : ExactOn (361/1250) (289/1000) := C195_0.exactCell

namespace C196_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks193,reachable193,excChecked,by s27_certificate,by s27_certificate,covered193⟩
theorem exactCell : ExactOn (289/1000) (723/2500) := middleCell ordered195 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero195)
end C196_0

theorem band196 : ExactOn (289/1000) (723/2500) := C196_0.exactCell

namespace C197_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks193,reachable193,excChecked,by s27_certificate,by s27_certificate,covered193⟩
theorem exactCell : ExactOn (723/2500) (1447/5000) := middleCell ordered196 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero196)
end C197_0

theorem band197 : ExactOn (723/2500) (1447/5000) := C197_0.exactCell

namespace C198_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (1447/5000) (181/625) := middleCell ordered197 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero197)
end C198_0

theorem band198 : ExactOn (1447/5000) (181/625) := C198_0.exactCell

namespace C199_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (181/625) (1449/5000) := middleCell ordered198 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero198)
end C199_0

theorem band199 : ExactOn (181/625) (1449/5000) := C199_0.exactCell

theorem chunk190 : ExactOn (1439/5000) (1449/5000) := (join (join (join band190 band191) (join band192 (join band193 band194))) (join (join band195 band196) (join band197 (join band198 band199))))

end Bellman.SO2.S27.InteriorCells
