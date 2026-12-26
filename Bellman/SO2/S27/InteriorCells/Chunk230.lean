import Bellman.SO2.S27.InteriorCells.ForceBlock225
import Bellman.SO2.S27.InteriorCells.ForceBlock230
import Bellman.SO2.S27.InteriorCells.ForceBlock235
import Bellman.SO2.S27.InteriorGates.Band230
import Bellman.SO2.S27.InteriorGates.Band231
import Bellman.SO2.S27.InteriorGates.Band232
import Bellman.SO2.S27.InteriorGates.Band233
import Bellman.SO2.S27.InteriorGates.Band234
import Bellman.SO2.S27.InteriorGates.Band235
import Bellman.SO2.S27.InteriorGates.Band236
import Bellman.SO2.S27.InteriorGates.Band237
import Bellman.SO2.S27.InteriorGates.Band238
import Bellman.SO2.S27.InteriorGates.Band239
import Bellman.SO2.S27.RefinementTables.T229
import Bellman.SO2.S27.RefinementTables.T235

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C230_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks229,reachable229,excChecked,by s27_certificate,by s27_certificate,covered229⟩
theorem exactCell : ExactOn (1479/5000) (37/125) := middleCell ordered229 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero229)
end C230_0

theorem band230 : ExactOn (1479/5000) (37/125) := C230_0.exactCell

namespace C231_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks229,reachable229,excChecked,by s27_certificate,by s27_certificate,covered229⟩
theorem exactCell : ExactOn (37/125) (1481/5000) := middleCell ordered230 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero230)
end C231_0

theorem band231 : ExactOn (37/125) (1481/5000) := C231_0.exactCell

namespace C232_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks229,reachable229,excChecked,by s27_certificate,by s27_certificate,covered229⟩
theorem exactCell : ExactOn (1481/5000) (741/2500) := middleCell ordered231 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero231)
end C232_0

theorem band232 : ExactOn (1481/5000) (741/2500) := C232_0.exactCell

namespace C233_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks229,reachable229,excChecked,by s27_certificate,by s27_certificate,covered229⟩
theorem exactCell : ExactOn (741/2500) (1483/5000) := middleCell ordered232 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero232)
end C233_0

theorem band233 : ExactOn (741/2500) (1483/5000) := C233_0.exactCell

namespace C234_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks229,reachable229,excChecked,by s27_certificate,by s27_certificate,covered229⟩
theorem exactCell : ExactOn (1483/5000) (371/1250) := middleCell ordered233 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero233)
end C234_0

theorem band234 : ExactOn (1483/5000) (371/1250) := C234_0.exactCell

namespace C235_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks235,reachable235,excChecked,by s27_certificate,by s27_certificate,covered235⟩
theorem exactCell : ExactOn (371/1250) (297/1000) := middleCell ordered234 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero234)
end C235_0

theorem band235 : ExactOn (371/1250) (297/1000) := C235_0.exactCell

namespace C236_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks235,reachable235,excChecked,by s27_certificate,by s27_certificate,covered235⟩
theorem exactCell : ExactOn (297/1000) (743/2500) := middleCell ordered235 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero235)
end C236_0

theorem band236 : ExactOn (297/1000) (743/2500) := C236_0.exactCell

namespace C237_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks235,reachable235,excChecked,by s27_certificate,by s27_certificate,covered235⟩
theorem exactCell : ExactOn (743/2500) (1487/5000) := middleCell ordered236 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero236)
end C237_0

theorem band237 : ExactOn (743/2500) (1487/5000) := C237_0.exactCell

namespace C238_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks235,reachable235,excChecked,by s27_certificate,by s27_certificate,covered235⟩
theorem exactCell : ExactOn (1487/5000) (186/625) := middleCell ordered237 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero237)
end C238_0

theorem band238 : ExactOn (1487/5000) (186/625) := C238_0.exactCell

namespace C239_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks235,reachable235,excChecked,by s27_certificate,by s27_certificate,covered235⟩
theorem exactCell : ExactOn (186/625) (1489/5000) := middleCell ordered238 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero238)
end C239_0

theorem band239 : ExactOn (186/625) (1489/5000) := C239_0.exactCell

theorem chunk230 : ExactOn (1479/5000) (1489/5000) := (join (join (join band230 band231) (join band232 (join band233 band234))) (join (join band235 band236) (join band237 (join band238 band239))))

end Bellman.SO2.S27.InteriorCells
