import Bellman.SO2.S27.InteriorCells.ForceBlock255
import Bellman.SO2.S27.InteriorCells.ForceBlock260
import Bellman.SO2.S27.InteriorCells.ForceBlock265
import Bellman.SO2.S27.InteriorGates.Band260
import Bellman.SO2.S27.InteriorGates.Band261
import Bellman.SO2.S27.InteriorGates.Band262
import Bellman.SO2.S27.InteriorGates.Band263
import Bellman.SO2.S27.InteriorGates.Band264
import Bellman.SO2.S27.InteriorGates.Band265
import Bellman.SO2.S27.InteriorGates.Band266
import Bellman.SO2.S27.InteriorGates.Band267
import Bellman.SO2.S27.InteriorGates.Band268
import Bellman.SO2.S27.InteriorGates.Band269
import Bellman.SO2.S27.RefinementTables.T243
import Bellman.SO2.S27.RefinementTables.T265

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C260_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (1509/5000) (151/500) := middleCell ordered259 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero259)
end C260_0

theorem band260 : ExactOn (1509/5000) (151/500) := C260_0.exactCell

namespace C261_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (151/500) (1511/5000) := middleCell ordered260 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero260)
end C261_0

theorem band261 : ExactOn (151/500) (1511/5000) := C261_0.exactCell

namespace C262_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (1511/5000) (189/625) := middleCell ordered261 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero261)
end C262_0

theorem band262 : ExactOn (1511/5000) (189/625) := C262_0.exactCell

namespace C263_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (189/625) (1513/5000) := middleCell ordered262 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero262)
end C263_0

theorem band263 : ExactOn (189/625) (1513/5000) := C263_0.exactCell

namespace C264_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks243,reachable243,excChecked,by s27_certificate,by s27_certificate,covered243⟩
theorem exactCell : ExactOn (1513/5000) (757/2500) := middleCell ordered263 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero263)
end C264_0

theorem band264 : ExactOn (1513/5000) (757/2500) := C264_0.exactCell

namespace C265_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (757/2500) (3029/10000) := middleCell ordered264 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero264)
end C265_0

namespace C265_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (3029/10000) (303/1000) := middleCell ordered264 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero264)
end C265_1

theorem band265 : ExactOn (757/2500) (303/1000) := (join C265_0.exactCell C265_1.exactCell)

namespace C266_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (303/1000) (3031/10000) := middleCell ordered265 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero265)
end C266_0

namespace C266_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (3031/10000) (379/1250) := middleCell ordered265 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero265)
end C266_1

theorem band266 : ExactOn (303/1000) (379/1250) := (join C266_0.exactCell C266_1.exactCell)

namespace C267_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (379/1250) (3033/10000) := middleCell ordered266 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero266)
end C267_0

namespace C267_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (3033/10000) (1517/5000) := middleCell ordered266 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero266)
end C267_1

theorem band267 : ExactOn (379/1250) (1517/5000) := (join C267_0.exactCell C267_1.exactCell)

namespace C268_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (1517/5000) (607/2000) := middleCell ordered267 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero267)
end C268_0

namespace C268_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (607/2000) (759/2500) := middleCell ordered267 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero267)
end C268_1

theorem band268 : ExactOn (1517/5000) (759/2500) := (join C268_0.exactCell C268_1.exactCell)

namespace C269_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (759/2500) (3037/10000) := middleCell ordered268 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero268)
end C269_0

namespace C269_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (3037/10000) (1519/5000) := middleCell ordered268 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero268)
end C269_1

theorem band269 : ExactOn (759/2500) (1519/5000) := (join C269_0.exactCell C269_1.exactCell)

theorem chunk260 : ExactOn (1509/5000) (1519/5000) := (join (join (join band260 band261) (join band262 (join band263 band264))) (join (join band265 band266) (join band267 (join band268 band269))))

end Bellman.SO2.S27.InteriorCells
