import Bellman.SO2.S27.InteriorCells.ForceBlock195
import Bellman.SO2.S27.InteriorCells.ForceBlock200
import Bellman.SO2.S27.InteriorCells.ForceBlock205
import Bellman.SO2.S27.InteriorGates.Band200
import Bellman.SO2.S27.InteriorGates.Band201
import Bellman.SO2.S27.InteriorGates.Band202
import Bellman.SO2.S27.InteriorGates.Band203
import Bellman.SO2.S27.InteriorGates.Band204
import Bellman.SO2.S27.InteriorGates.Band205
import Bellman.SO2.S27.InteriorGates.Band206
import Bellman.SO2.S27.InteriorGates.Band207
import Bellman.SO2.S27.InteriorGates.Band208
import Bellman.SO2.S27.InteriorGates.Band209
import Bellman.SO2.S27.RefinementTables.T198

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C200_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (1449/5000) (29/100) := middleCell ordered199 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero199)
end C200_0

theorem band200 : ExactOn (1449/5000) (29/100) := C200_0.exactCell

namespace C201_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (29/100) (1451/5000) := middleCell ordered200 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero200)
end C201_0

theorem band201 : ExactOn (29/100) (1451/5000) := C201_0.exactCell

namespace C202_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (1451/5000) (363/1250) := middleCell ordered201 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero201)
end C202_0

theorem band202 : ExactOn (1451/5000) (363/1250) := C202_0.exactCell

namespace C203_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (363/1250) (1453/5000) := middleCell ordered202 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero202)
end C203_0

theorem band203 : ExactOn (363/1250) (1453/5000) := C203_0.exactCell

namespace C204_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (1453/5000) (727/2500) := middleCell ordered203 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero203)
end C204_0

theorem band204 : ExactOn (1453/5000) (727/2500) := C204_0.exactCell

namespace C205_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (727/2500) (291/1000) := middleCell ordered204 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero204)
end C205_0

theorem band205 : ExactOn (727/2500) (291/1000) := C205_0.exactCell

namespace C206_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (291/1000) (182/625) := middleCell ordered205 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero205)
end C206_0

theorem band206 : ExactOn (291/1000) (182/625) := C206_0.exactCell

namespace C207_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (182/625) (1457/5000) := middleCell ordered206 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero206)
end C207_0

theorem band207 : ExactOn (182/625) (1457/5000) := C207_0.exactCell

namespace C208_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (1457/5000) (729/2500) := middleCell ordered207 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero207)
end C208_0

theorem band208 : ExactOn (1457/5000) (729/2500) := C208_0.exactCell

namespace C209_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (729/2500) (1459/5000) := middleCell ordered208 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero208)
end C209_0

theorem band209 : ExactOn (729/2500) (1459/5000) := C209_0.exactCell

theorem chunk200 : ExactOn (1449/5000) (1459/5000) := (join (join (join band200 band201) (join band202 (join band203 band204))) (join (join band205 band206) (join band207 (join band208 band209))))

end Bellman.SO2.S27.InteriorCells
