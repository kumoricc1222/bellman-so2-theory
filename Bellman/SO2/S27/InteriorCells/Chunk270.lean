import Bellman.SO2.S27.InteriorCells.ForceBlock265
import Bellman.SO2.S27.InteriorCells.ForceBlock270
import Bellman.SO2.S27.InteriorCells.ForceBlock275
import Bellman.SO2.S27.InteriorGates.Band270
import Bellman.SO2.S27.InteriorGates.Band271
import Bellman.SO2.S27.InteriorGates.Band272
import Bellman.SO2.S27.InteriorGates.Band273
import Bellman.SO2.S27.InteriorGates.Band274
import Bellman.SO2.S27.InteriorGates.Band275
import Bellman.SO2.S27.InteriorGates.Band276
import Bellman.SO2.S27.InteriorGates.Band277
import Bellman.SO2.S27.InteriorGates.Band278
import Bellman.SO2.S27.InteriorGates.Band279
import Bellman.SO2.S27.RefinementTables.T265
import Bellman.SO2.S27.RefinementTables.T278

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C270_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (1519/5000) (3039/10000) := middleCell ordered269 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero269)
end C270_0

namespace C270_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (3039/10000) (38/125) := middleCell ordered269 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero269)
end C270_1

theorem band270 : ExactOn (1519/5000) (38/125) := (join C270_0.exactCell C270_1.exactCell)

namespace C271_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (38/125) (3041/10000) := middleCell ordered270 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero270)
end C271_0

namespace C271_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (3041/10000) (1521/5000) := middleCell ordered270 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero270)
end C271_1

theorem band271 : ExactOn (38/125) (1521/5000) := (join C271_0.exactCell C271_1.exactCell)

namespace C272_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (1521/5000) (3043/10000) := middleCell ordered271 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero271)
end C272_0

namespace C272_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (3043/10000) (761/2500) := middleCell ordered271 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero271)
end C272_1

theorem band272 : ExactOn (1521/5000) (761/2500) := (join C272_0.exactCell C272_1.exactCell)

namespace C273_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (761/2500) (6089/20000) := middleCell ordered272 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero272)
end C273_0

namespace C273_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (6089/20000) (609/2000) := middleCell ordered272 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero272)
end C273_1

namespace C273_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (609/2000) (6091/20000) := middleCell ordered272 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero272)
end C273_2

namespace C273_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (6091/20000) (1523/5000) := middleCell ordered272 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero272)
end C273_3

theorem band273 : ExactOn (761/2500) (1523/5000) := (join (join C273_0.exactCell C273_1.exactCell) (join C273_2.exactCell C273_3.exactCell))

namespace C274_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (1523/5000) (6093/20000) := middleCell ordered273 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero273)
end C274_0

namespace C274_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (6093/20000) (3047/10000) := middleCell ordered273 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero273)
end C274_1

namespace C274_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (3047/10000) (1219/4000) := middleCell ordered273 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero273)
end C274_2

namespace C274_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (1219/4000) (381/1250) := middleCell ordered273 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero273)
end C274_3

theorem band274 : ExactOn (1523/5000) (381/1250) := (join (join C274_0.exactCell C274_1.exactCell) (join C274_2.exactCell C274_3.exactCell))

namespace C275_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (381/1250) (6097/20000) := middleCell ordered274 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero274)
end C275_0

namespace C275_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (6097/20000) (3049/10000) := middleCell ordered274 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero274)
end C275_1

namespace C275_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (3049/10000) (6099/20000) := middleCell ordered274 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero274)
end C275_2

namespace C275_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (6099/20000) (61/200) := middleCell ordered274 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero274)
end C275_3

theorem band275 : ExactOn (381/1250) (61/200) := (join (join C275_0.exactCell C275_1.exactCell) (join C275_2.exactCell C275_3.exactCell))

namespace C276_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (61/200) (6101/20000) := middleCell ordered275 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero275)
end C276_0

namespace C276_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (6101/20000) (3051/10000) := middleCell ordered275 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero275)
end C276_1

namespace C276_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (3051/10000) (6103/20000) := middleCell ordered275 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero275)
end C276_2

namespace C276_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (6103/20000) (763/2500) := middleCell ordered275 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero275)
end C276_3

theorem band276 : ExactOn (61/200) (763/2500) := (join (join C276_0.exactCell C276_1.exactCell) (join C276_2.exactCell C276_3.exactCell))

namespace C277_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (763/2500) (1221/4000) := middleCell ordered276 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero276)
end C277_0

namespace C277_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (1221/4000) (3053/10000) := middleCell ordered276 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero276)
end C277_1

namespace C277_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (3053/10000) (6107/20000) := middleCell ordered276 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero276)
end C277_2

namespace C277_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (6107/20000) (2443/8000) := middleCell ordered276 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero276)
end C277_3

namespace C277_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks265,reachable265,excChecked,by s27_certificate,by s27_certificate,covered265⟩
theorem exactCell : ExactOn (2443/8000) (1527/5000) := middleCell ordered276 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero276)
end C277_4

theorem band277 : ExactOn (763/2500) (1527/5000) := (join (join C277_0.exactCell C277_1.exactCell) (join C277_2.exactCell (join C277_3.exactCell C277_4.exactCell)))

namespace C278_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (1527/5000) (12217/40000) := middleCell ordered277 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero277)
end C278_0

namespace C278_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (12217/40000) (6109/20000) := middleCell ordered277 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero277)
end C278_1

namespace C278_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (6109/20000) (12219/40000) := middleCell ordered277 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero277)
end C278_2

namespace C278_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (12219/40000) (611/2000) := middleCell ordered277 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero277)
end C278_3

namespace C278_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (611/2000) (12221/40000) := middleCell ordered277 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero277)
end C278_4

namespace C278_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (12221/40000) (6111/20000) := middleCell ordered277 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero277)
end C278_5

namespace C278_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (6111/20000) (12223/40000) := middleCell ordered277 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero277)
end C278_6

namespace C278_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (12223/40000) (191/625) := middleCell ordered277 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero277)
end C278_7

theorem band278 : ExactOn (1527/5000) (191/625) := (join (join (join C278_0.exactCell C278_1.exactCell) (join C278_2.exactCell C278_3.exactCell)) (join (join C278_4.exactCell C278_5.exactCell) (join C278_6.exactCell C278_7.exactCell)))

namespace C279_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (191/625) (489/1600) := middleCell ordered278 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero278)
end C279_0

namespace C279_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (489/1600) (6113/20000) := middleCell ordered278 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero278)
end C279_1

namespace C279_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (6113/20000) (12227/40000) := middleCell ordered278 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero278)
end C279_2

namespace C279_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (12227/40000) (3057/10000) := middleCell ordered278 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero278)
end C279_3

namespace C279_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (3057/10000) (12229/40000) := middleCell ordered278 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero278)
end C279_4

namespace C279_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (12229/40000) (1223/4000) := middleCell ordered278 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero278)
end C279_5

namespace C279_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (1223/4000) (12231/40000) := middleCell ordered278 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero278)
end C279_6

namespace C279_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (12231/40000) (24463/80000) := middleCell ordered278 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero278)
end C279_7

namespace C279_8
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks278,reachable278,excChecked,by s27_certificate,by s27_certificate,covered278⟩
theorem exactCell : ExactOn (24463/80000) (1529/5000) := middleCell ordered278 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero278)
end C279_8

theorem band279 : ExactOn (191/625) (1529/5000) := (join (join (join C279_0.exactCell C279_1.exactCell) (join C279_2.exactCell C279_3.exactCell)) (join (join C279_4.exactCell C279_5.exactCell) (join C279_6.exactCell (join C279_7.exactCell C279_8.exactCell))))

theorem chunk270 : ExactOn (1519/5000) (1529/5000) := (join (join (join band270 band271) (join band272 (join band273 band274))) (join (join band275 band276) (join band277 (join band278 band279))))

end Bellman.SO2.S27.InteriorCells
