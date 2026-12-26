import Bellman.SO2.S27.InteriorCells.ForceBlock235
import Bellman.SO2.S27.InteriorCells.ForceBlock240
import Bellman.SO2.S27.InteriorCells.ForceBlock245
import Bellman.SO2.S27.InteriorGates.Band240
import Bellman.SO2.S27.InteriorGates.Band241
import Bellman.SO2.S27.InteriorGates.Band242
import Bellman.SO2.S27.InteriorGates.Band243
import Bellman.SO2.S27.InteriorGates.Band244
import Bellman.SO2.S27.InteriorGates.Band245
import Bellman.SO2.S27.InteriorGates.Band246
import Bellman.SO2.S27.InteriorGates.Band247
import Bellman.SO2.S27.InteriorGates.Band248
import Bellman.SO2.S27.InteriorGates.Band249
import Bellman.SO2.S27.RefinementTables.T235
import Bellman.SO2.S27.RefinementTables.T243

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C240_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks235,reachable235,excChecked,by s27_certificate,by s27_certificate,covered235⟩
theorem exactCell : ExactOn (1489/5000) (149/500) := middleCell ordered239 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero239)
end C240_0

theorem band240 : ExactOn (1489/5000) (149/500) := C240_0.exactCell

namespace C241_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks235,reachable235,excChecked,by s27_certificate,by s27_certificate,covered235⟩
theorem exactCell : ExactOn (149/500) (1491/5000) := middleCell ordered240 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero240)
end C241_0

theorem band241 : ExactOn (149/500) (1491/5000) := C241_0.exactCell

namespace C242_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks235,reachable235,excChecked,by s27_certificate,by s27_certificate,covered235⟩
theorem exactCell : ExactOn (1491/5000) (373/1250) := middleCell ordered241 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero241)
end C242_0

theorem band242 : ExactOn (1491/5000) (373/1250) := C242_0.exactCell

namespace C243_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (373/1250) (1493/5000) := middleCell ordered242 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero242)
end C243_0

theorem band243 : ExactOn (373/1250) (1493/5000) := C243_0.exactCell

namespace C244_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (1493/5000) (747/2500) := middleCell ordered243 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero243)
end C244_0

theorem band244 : ExactOn (1493/5000) (747/2500) := C244_0.exactCell

namespace C245_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (747/2500) (299/1000) := middleCell ordered244 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero244)
end C245_0

theorem band245 : ExactOn (747/2500) (299/1000) := C245_0.exactCell

namespace C246_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (299/1000) (187/625) := middleCell ordered245 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero245)
end C246_0

theorem band246 : ExactOn (299/1000) (187/625) := C246_0.exactCell

namespace C247_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (187/625) (1497/5000) := middleCell ordered246 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero246)
end C247_0

theorem band247 : ExactOn (187/625) (1497/5000) := C247_0.exactCell

namespace C248_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (1497/5000) (749/2500) := middleCell ordered247 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero247)
end C248_0

theorem band248 : ExactOn (1497/5000) (749/2500) := C248_0.exactCell

namespace C249_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (749/2500) (1499/5000) := middleCell ordered248 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero248)
end C249_0

theorem band249 : ExactOn (749/2500) (1499/5000) := C249_0.exactCell

theorem chunk240 : ExactOn (1489/5000) (1499/5000) := (join (join (join band240 band241) (join band242 (join band243 band244))) (join (join band245 band246) (join band247 (join band248 band249))))

end Bellman.SO2.S27.InteriorCells
