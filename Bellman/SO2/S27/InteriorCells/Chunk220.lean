import Bellman.SO2.S27.InteriorCells.ForceBlock215
import Bellman.SO2.S27.InteriorCells.ForceBlock220
import Bellman.SO2.S27.InteriorCells.ForceBlock225
import Bellman.SO2.S27.InteriorGates.Band220
import Bellman.SO2.S27.InteriorGates.Band221
import Bellman.SO2.S27.InteriorGates.Band222
import Bellman.SO2.S27.InteriorGates.Band223
import Bellman.SO2.S27.InteriorGates.Band224
import Bellman.SO2.S27.InteriorGates.Band225
import Bellman.SO2.S27.InteriorGates.Band226
import Bellman.SO2.S27.InteriorGates.Band227
import Bellman.SO2.S27.InteriorGates.Band228
import Bellman.SO2.S27.InteriorGates.Band229
import Bellman.SO2.S27.RefinementTables.T198
import Bellman.SO2.S27.RefinementTables.T228
import Bellman.SO2.S27.RefinementTables.T229

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C220_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (1469/5000) (147/500) := middleCell ordered219 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero219)
end C220_0

theorem band220 : ExactOn (1469/5000) (147/500) := C220_0.exactCell

namespace C221_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (147/500) (1471/5000) := middleCell ordered220 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero220)
end C221_0

theorem band221 : ExactOn (147/500) (1471/5000) := C221_0.exactCell

namespace C222_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (1471/5000) (184/625) := middleCell ordered221 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero221)
end C222_0

theorem band222 : ExactOn (1471/5000) (184/625) := C222_0.exactCell

namespace C223_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (184/625) (1473/5000) := middleCell ordered222 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero222)
end C223_0

theorem band223 : ExactOn (184/625) (1473/5000) := C223_0.exactCell

namespace C224_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (1473/5000) (737/2500) := middleCell ordered223 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero223)
end C224_0

theorem band224 : ExactOn (1473/5000) (737/2500) := C224_0.exactCell

namespace C225_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (737/2500) (59/200) := middleCell ordered224 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero224)
end C225_0

theorem band225 : ExactOn (737/2500) (59/200) := C225_0.exactCell

namespace C226_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (59/200) (369/1250) := middleCell ordered225 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero225)
end C226_0

theorem band226 : ExactOn (59/200) (369/1250) := C226_0.exactCell

namespace C227_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks198,reachable198,excChecked,by s27_certificate,by s27_certificate,covered198⟩
theorem exactCell : ExactOn (369/1250) (1477/5000) := middleCell ordered226 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero226)
end C227_0

theorem band227 : ExactOn (369/1250) (1477/5000) := C227_0.exactCell

namespace C228_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks228,reachable228,excChecked,by s27_certificate,by s27_certificate,covered228⟩
theorem exactCell : ExactOn (1477/5000) (739/2500) := middleCell ordered227 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero227)
end C228_0

theorem band228 : ExactOn (1477/5000) (739/2500) := C228_0.exactCell

namespace C229_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks229,reachable229,excChecked,by s27_certificate,by s27_certificate,covered229⟩
theorem exactCell : ExactOn (739/2500) (1479/5000) := middleCell ordered228 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero228)
end C229_0

theorem band229 : ExactOn (739/2500) (1479/5000) := C229_0.exactCell

theorem chunk220 : ExactOn (1469/5000) (1479/5000) := (join (join (join band220 band221) (join band222 (join band223 band224))) (join (join band225 band226) (join band227 (join band228 band229))))

end Bellman.SO2.S27.InteriorCells
