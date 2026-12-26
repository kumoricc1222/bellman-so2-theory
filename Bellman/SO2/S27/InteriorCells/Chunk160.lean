import Bellman.SO2.S27.InteriorCells.ForceBlock160
import Bellman.SO2.S27.InteriorCells.ForceBlock165
import Bellman.SO2.S27.InteriorGates.Band160
import Bellman.SO2.S27.InteriorGates.Band161
import Bellman.SO2.S27.InteriorGates.Band162
import Bellman.SO2.S27.InteriorGates.Band163
import Bellman.SO2.S27.InteriorGates.Band164
import Bellman.SO2.S27.InteriorGates.Band165
import Bellman.SO2.S27.InteriorGates.Band166
import Bellman.SO2.S27.InteriorGates.Band167
import Bellman.SO2.S27.InteriorGates.Band168
import Bellman.SO2.S27.InteriorGates.Band169
import Bellman.SO2.S27.RefinementTables.T158
import Bellman.SO2.S27.RefinementTables.T163
import Bellman.SO2.S27.RefinementTables.T164
import Bellman.SO2.S27.RefinementTables.T165

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C160_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (141/500) (11281/40000) := middleCell ordered160 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C160_0

namespace C160_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (11281/40000) (5641/20000) := middleCell ordered160 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C160_1

namespace C160_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (5641/20000) (11283/40000) := middleCell ordered160 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C160_2

namespace C160_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (11283/40000) (2821/10000) := middleCell ordered160 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C160_3

namespace C160_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (2821/10000) (2257/8000) := middleCell ordered160 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C160_4

namespace C160_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (2257/8000) (5643/20000) := middleCell ordered160 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C160_5

namespace C160_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (5643/20000) (11287/40000) := middleCell ordered160 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C160_6

namespace C160_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (11287/40000) (1411/5000) := middleCell ordered160 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C160_7

theorem band160 : ExactOn (141/500) (1411/5000) := (join (join (join C160_0.exactCell C160_1.exactCell) (join C160_2.exactCell C160_3.exactCell)) (join (join C160_4.exactCell C160_5.exactCell) (join C160_6.exactCell C160_7.exactCell)))

namespace C161_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (1411/5000) (11289/40000) := middleCell ordered161 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C161_0

namespace C161_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (11289/40000) (1129/4000) := middleCell ordered161 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C161_1

namespace C161_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (1129/4000) (11291/40000) := middleCell ordered161 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C161_2

namespace C161_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (11291/40000) (2823/10000) := middleCell ordered161 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C161_3

namespace C161_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (2823/10000) (11293/40000) := middleCell ordered161 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C161_4

namespace C161_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (11293/40000) (5647/20000) := middleCell ordered161 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C161_5

namespace C161_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (5647/20000) (2259/8000) := middleCell ordered161 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C161_6

namespace C161_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (2259/8000) (353/1250) := middleCell ordered161 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C161_7

theorem band161 : ExactOn (1411/5000) (353/1250) := (join (join (join C161_0.exactCell C161_1.exactCell) (join C161_2.exactCell C161_3.exactCell)) (join (join C161_4.exactCell C161_5.exactCell) (join C161_6.exactCell C161_7.exactCell)))

namespace C162_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (353/1250) (11297/40000) := middleCell ordered162 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C162_0

namespace C162_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (11297/40000) (5649/20000) := middleCell ordered162 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C162_1

namespace C162_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (5649/20000) (11299/40000) := middleCell ordered162 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C162_2

namespace C162_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (11299/40000) (113/400) := middleCell ordered162 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C162_3

namespace C162_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (113/400) (11301/40000) := middleCell ordered162 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C162_4

namespace C162_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (11301/40000) (5651/20000) := middleCell ordered162 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C162_5

namespace C162_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (5651/20000) (11303/40000) := middleCell ordered162 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C162_6

namespace C162_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks158,reachable158,excChecked,by s27_certificate,by s27_certificate,covered158⟩
theorem exactCell : ExactOn (11303/40000) (1413/5000) := middleCell ordered162 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C162_7

theorem band162 : ExactOn (353/1250) (1413/5000) := (join (join (join C162_0.exactCell C162_1.exactCell) (join C162_2.exactCell C162_3.exactCell)) (join (join C162_4.exactCell C162_5.exactCell) (join C162_6.exactCell C162_7.exactCell)))

namespace C163_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks163,reachable163,excChecked,by s27_certificate,by s27_certificate,covered163⟩
theorem exactCell : ExactOn (1413/5000) (2261/8000) := middleCell ordered163 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C163_0

namespace C163_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks163,reachable163,excChecked,by s27_certificate,by s27_certificate,covered163⟩
theorem exactCell : ExactOn (2261/8000) (5653/20000) := middleCell ordered163 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C163_1

namespace C163_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks163,reachable163,excChecked,by s27_certificate,by s27_certificate,covered163⟩
theorem exactCell : ExactOn (5653/20000) (11307/40000) := middleCell ordered163 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C163_2

namespace C163_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks163,reachable163,excChecked,by s27_certificate,by s27_certificate,covered163⟩
theorem exactCell : ExactOn (11307/40000) (2827/10000) := middleCell ordered163 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C163_3

namespace C163_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks163,reachable163,excChecked,by s27_certificate,by s27_certificate,covered163⟩
theorem exactCell : ExactOn (2827/10000) (11309/40000) := middleCell ordered163 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C163_4

namespace C163_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks163,reachable163,excChecked,by s27_certificate,by s27_certificate,covered163⟩
theorem exactCell : ExactOn (11309/40000) (1131/4000) := middleCell ordered163 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C163_5

namespace C163_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks163,reachable163,excChecked,by s27_certificate,by s27_certificate,covered163⟩
theorem exactCell : ExactOn (1131/4000) (11311/40000) := middleCell ordered163 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C163_6

namespace C163_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks163,reachable163,excChecked,by s27_certificate,by s27_certificate,covered163⟩
theorem exactCell : ExactOn (11311/40000) (707/2500) := middleCell ordered163 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C163_7

theorem band163 : ExactOn (1413/5000) (707/2500) := (join (join (join C163_0.exactCell C163_1.exactCell) (join C163_2.exactCell C163_3.exactCell)) (join (join C163_4.exactCell C163_5.exactCell) (join C163_6.exactCell C163_7.exactCell)))

namespace C164_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks164,reachable164,excChecked,by s27_certificate,by s27_certificate,covered164⟩
theorem exactCell : ExactOn (707/2500) (11313/40000) := middleCell ordered164 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C164_0

namespace C164_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks164,reachable164,excChecked,by s27_certificate,by s27_certificate,covered164⟩
theorem exactCell : ExactOn (11313/40000) (5657/20000) := middleCell ordered164 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C164_1

namespace C164_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks164,reachable164,excChecked,by s27_certificate,by s27_certificate,covered164⟩
theorem exactCell : ExactOn (5657/20000) (2263/8000) := middleCell ordered164 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C164_2

namespace C164_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks164,reachable164,excChecked,by s27_certificate,by s27_certificate,covered164⟩
theorem exactCell : ExactOn (2263/8000) (2829/10000) := middleCell ordered164 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C164_3

namespace C164_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks164,reachable164,excChecked,by s27_certificate,by s27_certificate,covered164⟩
theorem exactCell : ExactOn (2829/10000) (11317/40000) := middleCell ordered164 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C164_4

namespace C164_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks164,reachable164,excChecked,by s27_certificate,by s27_certificate,covered164⟩
theorem exactCell : ExactOn (11317/40000) (5659/20000) := middleCell ordered164 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C164_5

namespace C164_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks164,reachable164,excChecked,by s27_certificate,by s27_certificate,covered164⟩
theorem exactCell : ExactOn (5659/20000) (11319/40000) := middleCell ordered164 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C164_6

namespace C164_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks164,reachable164,excChecked,by s27_certificate,by s27_certificate,covered164⟩
theorem exactCell : ExactOn (11319/40000) (283/1000) := middleCell ordered164 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C164_7

theorem band164 : ExactOn (707/2500) (283/1000) := (join (join (join C164_0.exactCell C164_1.exactCell) (join C164_2.exactCell C164_3.exactCell)) (join (join C164_4.exactCell C164_5.exactCell) (join C164_6.exactCell C164_7.exactCell)))

namespace C165_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (283/1000) (11321/40000) := middleCell ordered165 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C165_0

namespace C165_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11321/40000) (5661/20000) := middleCell ordered165 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C165_1

namespace C165_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (5661/20000) (11323/40000) := middleCell ordered165 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C165_2

namespace C165_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11323/40000) (2831/10000) := middleCell ordered165 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C165_3

namespace C165_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (2831/10000) (453/1600) := middleCell ordered165 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C165_4

namespace C165_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (453/1600) (5663/20000) := middleCell ordered165 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C165_5

namespace C165_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (5663/20000) (11327/40000) := middleCell ordered165 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C165_6

namespace C165_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11327/40000) (177/625) := middleCell ordered165 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C165_7

theorem band165 : ExactOn (283/1000) (177/625) := (join (join (join C165_0.exactCell C165_1.exactCell) (join C165_2.exactCell C165_3.exactCell)) (join (join C165_4.exactCell C165_5.exactCell) (join C165_6.exactCell C165_7.exactCell)))

namespace C166_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (177/625) (11329/40000) := middleCell ordered166 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C166_0

namespace C166_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11329/40000) (1133/4000) := middleCell ordered166 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C166_1

namespace C166_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (1133/4000) (11331/40000) := middleCell ordered166 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C166_2

namespace C166_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11331/40000) (2833/10000) := middleCell ordered166 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C166_3

namespace C166_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (2833/10000) (11333/40000) := middleCell ordered166 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C166_4

namespace C166_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11333/40000) (5667/20000) := middleCell ordered166 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C166_5

namespace C166_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (5667/20000) (2267/8000) := middleCell ordered166 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C166_6

namespace C166_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (2267/8000) (1417/5000) := middleCell ordered166 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C166_7

theorem band166 : ExactOn (177/625) (1417/5000) := (join (join (join C166_0.exactCell C166_1.exactCell) (join C166_2.exactCell C166_3.exactCell)) (join (join C166_4.exactCell C166_5.exactCell) (join C166_6.exactCell C166_7.exactCell)))

namespace C167_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (1417/5000) (11337/40000) := middleCell ordered167 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C167_0

namespace C167_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11337/40000) (5669/20000) := middleCell ordered167 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C167_1

namespace C167_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (5669/20000) (11339/40000) := middleCell ordered167 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C167_2

namespace C167_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11339/40000) (567/2000) := middleCell ordered167 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C167_3

namespace C167_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (567/2000) (11341/40000) := middleCell ordered167 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C167_4

namespace C167_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11341/40000) (5671/20000) := middleCell ordered167 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C167_5

namespace C167_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (5671/20000) (11343/40000) := middleCell ordered167 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C167_6

namespace C167_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11343/40000) (709/2500) := middleCell ordered167 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C167_7

theorem band167 : ExactOn (1417/5000) (709/2500) := (join (join (join C167_0.exactCell C167_1.exactCell) (join C167_2.exactCell C167_3.exactCell)) (join (join C167_4.exactCell C167_5.exactCell) (join C167_6.exactCell C167_7.exactCell)))

namespace C168_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (709/2500) (2269/8000) := middleCell ordered168 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C168_0

namespace C168_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (2269/8000) (5673/20000) := middleCell ordered168 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C168_1

namespace C168_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (5673/20000) (11347/40000) := middleCell ordered168 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C168_2

namespace C168_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11347/40000) (2837/10000) := middleCell ordered168 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C168_3

namespace C168_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (2837/10000) (11349/40000) := middleCell ordered168 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C168_4

namespace C168_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11349/40000) (227/800) := middleCell ordered168 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C168_5

namespace C168_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (227/800) (11351/40000) := middleCell ordered168 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C168_6

namespace C168_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11351/40000) (1419/5000) := middleCell ordered168 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C168_7

theorem band168 : ExactOn (709/2500) (1419/5000) := (join (join (join C168_0.exactCell C168_1.exactCell) (join C168_2.exactCell C168_3.exactCell)) (join (join C168_4.exactCell C168_5.exactCell) (join C168_6.exactCell C168_7.exactCell)))

namespace C169_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (1419/5000) (11353/40000) := middleCell ordered169 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C169_0

namespace C169_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11353/40000) (5677/20000) := middleCell ordered169 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C169_1

namespace C169_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (5677/20000) (2271/8000) := middleCell ordered169 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C169_2

namespace C169_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (2271/8000) (2839/10000) := middleCell ordered169 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C169_3

namespace C169_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (2839/10000) (11357/40000) := middleCell ordered169 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C169_4

namespace C169_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11357/40000) (5679/20000) := middleCell ordered169 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C169_5

namespace C169_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (5679/20000) (11359/40000) := middleCell ordered169 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C169_6

namespace C169_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11359/40000) (71/250) := middleCell ordered169 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C169_7

theorem band169 : ExactOn (1419/5000) (71/250) := (join (join (join C169_0.exactCell C169_1.exactCell) (join C169_2.exactCell C169_3.exactCell)) (join (join C169_4.exactCell C169_5.exactCell) (join C169_6.exactCell C169_7.exactCell)))

theorem chunk160 : ExactOn (141/500) (71/250) := (join (join (join band160 band161) (join band162 (join band163 band164))) (join (join band165 band166) (join band167 (join band168 band169))))

end Bellman.SO2.S27.InteriorCells
