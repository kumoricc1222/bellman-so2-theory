import Bellman.SO2.S27.InteriorCells.ForceBlock150
import Bellman.SO2.S27.InteriorCells.ForceBlock155
import Bellman.SO2.S27.InteriorGates.Band150
import Bellman.SO2.S27.InteriorGates.Band151
import Bellman.SO2.S27.InteriorGates.Band152
import Bellman.SO2.S27.InteriorGates.Band153
import Bellman.SO2.S27.InteriorGates.Band154
import Bellman.SO2.S27.InteriorGates.Band155
import Bellman.SO2.S27.InteriorGates.Band156
import Bellman.SO2.S27.InteriorGates.Band157
import Bellman.SO2.S27.InteriorGates.Band158
import Bellman.SO2.S27.InteriorGates.Band159
import Bellman.SO2.S27.RefinementTables.T150
import Bellman.SO2.S27.RefinementTables.T152
import Bellman.SO2.S27.RefinementTables.T156
import Bellman.SO2.S27.RefinementTables.T158

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C150_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks150,reachable150,excChecked,by s27_certificate,by s27_certificate,covered150⟩
theorem exactCell : ExactOn (7/25) (5601/20000) := middleCell ordered150 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C150_0

namespace C150_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks150,reachable150,excChecked,by s27_certificate,by s27_certificate,covered150⟩
theorem exactCell : ExactOn (5601/20000) (2801/10000) := middleCell ordered150 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C150_1

namespace C150_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks150,reachable150,excChecked,by s27_certificate,by s27_certificate,covered150⟩
theorem exactCell : ExactOn (2801/10000) (5603/20000) := middleCell ordered150 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C150_2

namespace C150_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks150,reachable150,excChecked,by s27_certificate,by s27_certificate,covered150⟩
theorem exactCell : ExactOn (5603/20000) (1401/5000) := middleCell ordered150 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C150_3

theorem band150 : ExactOn (7/25) (1401/5000) := (join (join C150_0.exactCell C150_1.exactCell) (join C150_2.exactCell C150_3.exactCell))

namespace C151_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks150,reachable150,excChecked,by s27_certificate,by s27_certificate,covered150⟩
theorem exactCell : ExactOn (1401/5000) (1121/4000) := middleCell ordered151 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C151_0

namespace C151_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks150,reachable150,excChecked,by s27_certificate,by s27_certificate,covered150⟩
theorem exactCell : ExactOn (1121/4000) (2803/10000) := middleCell ordered151 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C151_1

namespace C151_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks150,reachable150,excChecked,by s27_certificate,by s27_certificate,covered150⟩
theorem exactCell : ExactOn (2803/10000) (5607/20000) := middleCell ordered151 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C151_2

namespace C151_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks150,reachable150,excChecked,by s27_certificate,by s27_certificate,covered150⟩
theorem exactCell : ExactOn (5607/20000) (701/2500) := middleCell ordered151 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C151_3

theorem band151 : ExactOn (1401/5000) (701/2500) := (join (join C151_0.exactCell C151_1.exactCell) (join C151_2.exactCell C151_3.exactCell))

namespace C152_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (701/2500) (5609/20000) := middleCell ordered152 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C152_0

namespace C152_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (5609/20000) (561/2000) := middleCell ordered152 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C152_1

namespace C152_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (561/2000) (5611/20000) := middleCell ordered152 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C152_2

namespace C152_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (5611/20000) (1403/5000) := middleCell ordered152 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C152_3

theorem band152 : ExactOn (701/2500) (1403/5000) := (join (join C152_0.exactCell C152_1.exactCell) (join C152_2.exactCell C152_3.exactCell))

namespace C153_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (1403/5000) (5613/20000) := middleCell ordered153 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C153_0

namespace C153_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (5613/20000) (2807/10000) := middleCell ordered153 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C153_1

namespace C153_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (2807/10000) (1123/4000) := middleCell ordered153 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C153_2

namespace C153_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (1123/4000) (351/1250) := middleCell ordered153 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C153_3

theorem band153 : ExactOn (1403/5000) (351/1250) := (join (join C153_0.exactCell C153_1.exactCell) (join C153_2.exactCell C153_3.exactCell))

namespace C154_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (351/1250) (5617/20000) := middleCell ordered154 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C154_0

namespace C154_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (5617/20000) (2809/10000) := middleCell ordered154 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C154_1

namespace C154_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (2809/10000) (5619/20000) := middleCell ordered154 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C154_2

namespace C154_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (5619/20000) (281/1000) := middleCell ordered154 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C154_3

theorem band154 : ExactOn (351/1250) (281/1000) := (join (join C154_0.exactCell C154_1.exactCell) (join C154_2.exactCell C154_3.exactCell))

namespace C155_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (281/1000) (11241/40000) := middleCell ordered155 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C155_0

namespace C155_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (11241/40000) (5621/20000) := middleCell ordered155 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C155_1

namespace C155_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (5621/20000) (2811/10000) := middleCell ordered155 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C155_2

namespace C155_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (2811/10000) (5623/20000) := middleCell ordered155 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C155_3

namespace C155_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks152,reachable152,excChecked,by s27_certificate,by s27_certificate,covered152⟩
theorem exactCell : ExactOn (5623/20000) (703/2500) := middleCell ordered155 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C155_4

theorem band155 : ExactOn (281/1000) (703/2500) := (join (join C155_0.exactCell C155_1.exactCell) (join C155_2.exactCell (join C155_3.exactCell C155_4.exactCell)))

namespace C156_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks156,reachable156,excChecked,by s27_certificate,by s27_certificate,covered156⟩
theorem exactCell : ExactOn (703/2500) (11249/40000) := middleCell ordered156 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C156_0

namespace C156_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks156,reachable156,excChecked,by s27_certificate,by s27_certificate,covered156⟩
theorem exactCell : ExactOn (11249/40000) (9/32) := middleCell ordered156 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C156_1

namespace C156_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks156,reachable156,excChecked,by s27_certificate,by s27_certificate,covered156⟩
theorem exactCell : ExactOn (9/32) (2813/10000) := middleCell ordered156 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C156_2

namespace C156_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks156,reachable156,excChecked,by s27_certificate,by s27_certificate,covered156⟩
theorem exactCell : ExactOn (2813/10000) (5627/20000) := middleCell ordered156 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C156_3

namespace C156_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks156,reachable156,excChecked,by s27_certificate,by s27_certificate,covered156⟩
theorem exactCell : ExactOn (5627/20000) (1407/5000) := middleCell ordered156 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C156_4

theorem band156 : ExactOn (703/2500) (1407/5000) := (join (join C156_0.exactCell C156_1.exactCell) (join C156_2.exactCell (join C156_3.exactCell C156_4.exactCell)))

namespace C157_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks156,reachable156,excChecked,by s27_certificate,by s27_certificate,covered156⟩
theorem exactCell : ExactOn (1407/5000) (11257/40000) := middleCell ordered157 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C157_0

namespace C157_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks156,reachable156,excChecked,by s27_certificate,by s27_certificate,covered156⟩
theorem exactCell : ExactOn (11257/40000) (5629/20000) := middleCell ordered157 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C157_1

namespace C157_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks156,reachable156,excChecked,by s27_certificate,by s27_certificate,covered156⟩
theorem exactCell : ExactOn (5629/20000) (11259/40000) := middleCell ordered157 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C157_2

namespace C157_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks156,reachable156,excChecked,by s27_certificate,by s27_certificate,covered156⟩
theorem exactCell : ExactOn (11259/40000) (563/2000) := middleCell ordered157 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C157_3

namespace C157_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks156,reachable156,excChecked,by s27_certificate,by s27_certificate,covered156⟩
theorem exactCell : ExactOn (563/2000) (5631/20000) := middleCell ordered157 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C157_4

namespace C157_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks156,reachable156,excChecked,by s27_certificate,by s27_certificate,covered156⟩
theorem exactCell : ExactOn (5631/20000) (176/625) := middleCell ordered157 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C157_5

theorem band157 : ExactOn (1407/5000) (176/625) := (join (join C157_0.exactCell (join C157_1.exactCell C157_2.exactCell)) (join C157_3.exactCell (join C157_4.exactCell C157_5.exactCell)))

namespace C158_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (176/625) (2253/8000) := middleCell ordered158 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C158_0

namespace C158_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (2253/8000) (5633/20000) := middleCell ordered158 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C158_1

namespace C158_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (5633/20000) (11267/40000) := middleCell ordered158 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C158_2

namespace C158_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (11267/40000) (2817/10000) := middleCell ordered158 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C158_3

namespace C158_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (2817/10000) (11269/40000) := middleCell ordered158 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C158_4

namespace C158_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (11269/40000) (1127/4000) := middleCell ordered158 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C158_5

namespace C158_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (1127/4000) (11271/40000) := middleCell ordered158 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C158_6

namespace C158_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (11271/40000) (1409/5000) := middleCell ordered158 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C158_7

theorem band158 : ExactOn (176/625) (1409/5000) := (join (join (join C158_0.exactCell C158_1.exactCell) (join C158_2.exactCell C158_3.exactCell)) (join (join C158_4.exactCell C158_5.exactCell) (join C158_6.exactCell C158_7.exactCell)))

namespace C159_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (1409/5000) (11273/40000) := middleCell ordered159 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C159_0

namespace C159_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (11273/40000) (5637/20000) := middleCell ordered159 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C159_1

namespace C159_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (5637/20000) (451/1600) := middleCell ordered159 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C159_2

namespace C159_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (451/1600) (2819/10000) := middleCell ordered159 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C159_3

namespace C159_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (2819/10000) (11277/40000) := middleCell ordered159 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C159_4

namespace C159_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (11277/40000) (5639/20000) := middleCell ordered159 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C159_5

namespace C159_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (5639/20000) (11279/40000) := middleCell ordered159 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C159_6

namespace C159_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (11279/40000) (141/500) := middleCell ordered159 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C159_7

theorem band159 : ExactOn (1409/5000) (141/500) := (join (join (join C159_0.exactCell C159_1.exactCell) (join C159_2.exactCell C159_3.exactCell)) (join (join C159_4.exactCell C159_5.exactCell) (join C159_6.exactCell C159_7.exactCell)))

theorem chunk150 : ExactOn (7/25) (141/500) := (join (join (join band150 band151) (join band152 (join band153 band154))) (join (join band155 band156) (join band157 (join band158 band159))))

end Bellman.SO2.S27.InteriorCells
