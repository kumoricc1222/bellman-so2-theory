import Bellman.SO2.S27.InteriorCells.ForceBlock205
import Bellman.SO2.S27.InteriorCells.ForceBlock210
import Bellman.SO2.S27.InteriorCells.ForceBlock215
import Bellman.SO2.S27.InteriorGates.Band210
import Bellman.SO2.S27.InteriorGates.Band211
import Bellman.SO2.S27.InteriorGates.Band212
import Bellman.SO2.S27.InteriorGates.Band213
import Bellman.SO2.S27.InteriorGates.Band214
import Bellman.SO2.S27.InteriorGates.Band215
import Bellman.SO2.S27.InteriorGates.Band216
import Bellman.SO2.S27.InteriorGates.Band217
import Bellman.SO2.S27.InteriorGates.Band218
import Bellman.SO2.S27.InteriorGates.Band219
import Bellman.SO2.S27.RefinementTables.T198

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C210_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (1459/5000) (73/250) := middleCell ordered209 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero209)
end C210_0

theorem band210 : ExactOn (1459/5000) (73/250) := C210_0.exactCell

namespace C211_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (73/250) (1461/5000) := middleCell ordered210 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero210)
end C211_0

theorem band211 : ExactOn (73/250) (1461/5000) := C211_0.exactCell

namespace C212_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (1461/5000) (731/2500) := middleCell ordered211 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero211)
end C212_0

theorem band212 : ExactOn (1461/5000) (731/2500) := C212_0.exactCell

namespace C213_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (731/2500) (1463/5000) := middleCell ordered212 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero212)
end C213_0

theorem band213 : ExactOn (731/2500) (1463/5000) := C213_0.exactCell

namespace C214_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (1463/5000) (183/625) := middleCell ordered213 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero213)
end C214_0

theorem band214 : ExactOn (1463/5000) (183/625) := C214_0.exactCell

namespace C215_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (183/625) (293/1000) := middleCell ordered214 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero214)
end C215_0

theorem band215 : ExactOn (183/625) (293/1000) := C215_0.exactCell

namespace C216_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (293/1000) (733/2500) := middleCell ordered215 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero215)
end C216_0

theorem band216 : ExactOn (293/1000) (733/2500) := C216_0.exactCell

namespace C217_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (733/2500) (1467/5000) := middleCell ordered216 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero216)
end C217_0

theorem band217 : ExactOn (733/2500) (1467/5000) := C217_0.exactCell

namespace C218_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (1467/5000) (367/1250) := middleCell ordered217 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero217)
end C218_0

theorem band218 : ExactOn (1467/5000) (367/1250) := C218_0.exactCell

namespace C219_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (367/1250) (1469/5000) := middleCell ordered218 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero218)
end C219_0

theorem band219 : ExactOn (367/1250) (1469/5000) := C219_0.exactCell

theorem chunk210 : ExactOn (1459/5000) (1469/5000) := (join (join (join band210 band211) (join band212 (join band213 band214))) (join (join band215 band216) (join band217 (join band218 band219))))

end Bellman.SO2.S27.InteriorCells
