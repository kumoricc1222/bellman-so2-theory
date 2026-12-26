import Bellman.SO2.S27.InteriorCells.ForceBlock245
import Bellman.SO2.S27.InteriorCells.ForceBlock250
import Bellman.SO2.S27.InteriorCells.ForceBlock255
import Bellman.SO2.S27.InteriorGates.Band250
import Bellman.SO2.S27.InteriorGates.Band251
import Bellman.SO2.S27.InteriorGates.Band252
import Bellman.SO2.S27.InteriorGates.Band253
import Bellman.SO2.S27.InteriorGates.Band254
import Bellman.SO2.S27.InteriorGates.Band255
import Bellman.SO2.S27.InteriorGates.Band256
import Bellman.SO2.S27.InteriorGates.Band257
import Bellman.SO2.S27.InteriorGates.Band258
import Bellman.SO2.S27.InteriorGates.Band259
import Bellman.SO2.S27.RefinementTables.T243

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C250_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (1499/5000) (3/10) := middleCell ordered249 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero249)
end C250_0

theorem band250 : ExactOn (1499/5000) (3/10) := C250_0.exactCell

namespace C251_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (3/10) (1501/5000) := middleCell ordered250 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero250)
end C251_0

theorem band251 : ExactOn (3/10) (1501/5000) := C251_0.exactCell

namespace C252_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (1501/5000) (751/2500) := middleCell ordered251 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero251)
end C252_0

theorem band252 : ExactOn (1501/5000) (751/2500) := C252_0.exactCell

namespace C253_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (751/2500) (1503/5000) := middleCell ordered252 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero252)
end C253_0

theorem band253 : ExactOn (751/2500) (1503/5000) := C253_0.exactCell

namespace C254_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (1503/5000) (188/625) := middleCell ordered253 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero253)
end C254_0

theorem band254 : ExactOn (1503/5000) (188/625) := C254_0.exactCell

namespace C255_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (188/625) (301/1000) := middleCell ordered254 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero254)
end C255_0

theorem band255 : ExactOn (188/625) (301/1000) := C255_0.exactCell

namespace C256_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (301/1000) (753/2500) := middleCell ordered255 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero255)
end C256_0

theorem band256 : ExactOn (301/1000) (753/2500) := C256_0.exactCell

namespace C257_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (753/2500) (1507/5000) := middleCell ordered256 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero256)
end C257_0

theorem band257 : ExactOn (753/2500) (1507/5000) := C257_0.exactCell

namespace C258_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (1507/5000) (377/1250) := middleCell ordered257 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero257)
end C258_0

theorem band258 : ExactOn (1507/5000) (377/1250) := C258_0.exactCell

namespace C259_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (377/1250) (1509/5000) := middleCell ordered258 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero258)
end C259_0

theorem band259 : ExactOn (377/1250) (1509/5000) := C259_0.exactCell

theorem chunk250 : ExactOn (1499/5000) (1509/5000) := (join (join (join band250 band251) (join band252 (join band253 band254))) (join (join band255 band256) (join band257 (join band258 band259))))

end Bellman.SO2.S27.InteriorCells
