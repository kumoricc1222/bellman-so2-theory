import Bellman.SO2.S27.InteriorCells.ForceBlock175
import Bellman.SO2.S27.InteriorCells.ForceBlock180
import Bellman.SO2.S27.InteriorCells.ForceBlock185
import Bellman.SO2.S27.InteriorGates.Band180
import Bellman.SO2.S27.InteriorGates.Band181
import Bellman.SO2.S27.InteriorGates.Band182
import Bellman.SO2.S27.InteriorGates.Band183
import Bellman.SO2.S27.InteriorGates.Band184
import Bellman.SO2.S27.InteriorGates.Band185
import Bellman.SO2.S27.InteriorGates.Band186
import Bellman.SO2.S27.InteriorGates.Band187
import Bellman.SO2.S27.InteriorGates.Band188
import Bellman.SO2.S27.InteriorGates.Band189
import Bellman.SO2.S27.RefinementTables.T178

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C180_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks178,reachable178,excChecked,by s27_certificate,by s27_certificate,covered178⟩
theorem exactCell : ExactOn (1429/5000) (143/500) := middleCell ordered179 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero179)
end C180_0

theorem band180 : ExactOn (1429/5000) (143/500) := C180_0.exactCell

namespace C181_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks178,reachable178,excChecked,by s27_certificate,by s27_certificate,covered178⟩
theorem exactCell : ExactOn (143/500) (1431/5000) := middleCell ordered180 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero180)
end C181_0

theorem band181 : ExactOn (143/500) (1431/5000) := C181_0.exactCell

namespace C182_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks178,reachable178,excChecked,by s27_certificate,by s27_certificate,covered178⟩
theorem exactCell : ExactOn (1431/5000) (179/625) := middleCell ordered181 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero181)
end C182_0

theorem band182 : ExactOn (1431/5000) (179/625) := C182_0.exactCell

namespace C183_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks178,reachable178,excChecked,by s27_certificate,by s27_certificate,covered178⟩
theorem exactCell : ExactOn (179/625) (1433/5000) := middleCell ordered182 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero182)
end C183_0

theorem band183 : ExactOn (179/625) (1433/5000) := C183_0.exactCell

namespace C184_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks178,reachable178,excChecked,by s27_certificate,by s27_certificate,covered178⟩
theorem exactCell : ExactOn (1433/5000) (717/2500) := middleCell ordered183 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero183)
end C184_0

theorem band184 : ExactOn (1433/5000) (717/2500) := C184_0.exactCell

namespace C185_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks178,reachable178,excChecked,by s27_certificate,by s27_certificate,covered178⟩
theorem exactCell : ExactOn (717/2500) (287/1000) := middleCell ordered184 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero184)
end C185_0

theorem band185 : ExactOn (717/2500) (287/1000) := C185_0.exactCell

namespace C186_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks178,reachable178,excChecked,by s27_certificate,by s27_certificate,covered178⟩
theorem exactCell : ExactOn (287/1000) (359/1250) := middleCell ordered185 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero185)
end C186_0

theorem band186 : ExactOn (287/1000) (359/1250) := C186_0.exactCell

namespace C187_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks178,reachable178,excChecked,by s27_certificate,by s27_certificate,covered178⟩
theorem exactCell : ExactOn (359/1250) (1437/5000) := middleCell ordered186 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero186)
end C187_0

theorem band187 : ExactOn (359/1250) (1437/5000) := C187_0.exactCell

namespace C188_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks178,reachable178,excChecked,by s27_certificate,by s27_certificate,covered178⟩
theorem exactCell : ExactOn (1437/5000) (719/2500) := middleCell ordered187 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero187)
end C188_0

theorem band188 : ExactOn (1437/5000) (719/2500) := C188_0.exactCell

namespace C189_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks178,reachable178,excChecked,by s27_certificate,by s27_certificate,covered178⟩
theorem exactCell : ExactOn (719/2500) (1439/5000) := middleCell ordered188 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero188)
end C189_0

theorem band189 : ExactOn (719/2500) (1439/5000) := C189_0.exactCell

theorem chunk180 : ExactOn (1429/5000) (1439/5000) := (join (join (join band180 band181) (join band182 (join band183 band184))) (join (join band185 band186) (join band187 (join band188 band189))))

end Bellman.SO2.S27.InteriorCells
