import Bellman.SO2.S27.InteriorCells.ForceBlock130
import Bellman.SO2.S27.InteriorCells.ForceBlock135
import Bellman.SO2.S27.InteriorGates.Band130
import Bellman.SO2.S27.InteriorGates.Band131
import Bellman.SO2.S27.InteriorGates.Band132
import Bellman.SO2.S27.InteriorGates.Band133
import Bellman.SO2.S27.InteriorGates.Band134
import Bellman.SO2.S27.InteriorGates.Band135
import Bellman.SO2.S27.InteriorGates.Band136
import Bellman.SO2.S27.InteriorGates.Band137
import Bellman.SO2.S27.InteriorGates.Band138
import Bellman.SO2.S27.InteriorGates.Band139
import Bellman.SO2.S27.RefinementTables.T126
import Bellman.SO2.S27.RefinementTables.T134
import Bellman.SO2.S27.RefinementTables.T139

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C130_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (69/250) (5521/20000) := middleCell ordered130 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C130_0

namespace C130_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (5521/20000) (2761/10000) := middleCell ordered130 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C130_1

namespace C130_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (2761/10000) (5523/20000) := middleCell ordered130 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C130_2

namespace C130_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (5523/20000) (1381/5000) := middleCell ordered130 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C130_3

theorem band130 : ExactOn (69/250) (1381/5000) := (join (join C130_0.exactCell C130_1.exactCell) (join C130_2.exactCell C130_3.exactCell))

namespace C131_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (1381/5000) (221/800) := middleCell ordered131 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C131_0

namespace C131_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (221/800) (2763/10000) := middleCell ordered131 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C131_1

namespace C131_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (2763/10000) (5527/20000) := middleCell ordered131 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C131_2

namespace C131_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (5527/20000) (691/2500) := middleCell ordered131 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C131_3

theorem band131 : ExactOn (1381/5000) (691/2500) := (join (join C131_0.exactCell C131_1.exactCell) (join C131_2.exactCell C131_3.exactCell))

namespace C132_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (691/2500) (5529/20000) := middleCell ordered132 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C132_0

namespace C132_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (5529/20000) (553/2000) := middleCell ordered132 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C132_1

namespace C132_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (553/2000) (5531/20000) := middleCell ordered132 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C132_2

namespace C132_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (5531/20000) (1383/5000) := middleCell ordered132 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C132_3

theorem band132 : ExactOn (691/2500) (1383/5000) := (join (join C132_0.exactCell C132_1.exactCell) (join C132_2.exactCell C132_3.exactCell))

namespace C133_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (1383/5000) (5533/20000) := middleCell ordered133 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C133_0

namespace C133_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (5533/20000) (2767/10000) := middleCell ordered133 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C133_1

namespace C133_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (2767/10000) (1107/4000) := middleCell ordered133 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C133_2

namespace C133_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks126,reachable126,excChecked,by s27_certificate,by s27_certificate,covered126⟩
theorem exactCell : ExactOn (1107/4000) (173/625) := middleCell ordered133 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C133_3

theorem band133 : ExactOn (1383/5000) (173/625) := (join (join C133_0.exactCell C133_1.exactCell) (join C133_2.exactCell C133_3.exactCell))

namespace C134_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (173/625) (5537/20000) := middleCell ordered134 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C134_0

namespace C134_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (5537/20000) (2769/10000) := middleCell ordered134 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C134_1

namespace C134_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (2769/10000) (5539/20000) := middleCell ordered134 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C134_2

namespace C134_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (5539/20000) (277/1000) := middleCell ordered134 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C134_3

theorem band134 : ExactOn (173/625) (277/1000) := (join (join C134_0.exactCell C134_1.exactCell) (join C134_2.exactCell C134_3.exactCell))

namespace C135_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (277/1000) (5541/20000) := middleCell ordered135 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C135_0

namespace C135_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (5541/20000) (2771/10000) := middleCell ordered135 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C135_1

namespace C135_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (2771/10000) (5543/20000) := middleCell ordered135 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C135_2

namespace C135_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (5543/20000) (693/2500) := middleCell ordered135 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C135_3

theorem band135 : ExactOn (277/1000) (693/2500) := (join (join C135_0.exactCell C135_1.exactCell) (join C135_2.exactCell C135_3.exactCell))

namespace C136_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (693/2500) (1109/4000) := middleCell ordered136 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C136_0

namespace C136_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (1109/4000) (2773/10000) := middleCell ordered136 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C136_1

namespace C136_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (2773/10000) (5547/20000) := middleCell ordered136 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C136_2

namespace C136_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (5547/20000) (1387/5000) := middleCell ordered136 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C136_3

theorem band136 : ExactOn (693/2500) (1387/5000) := (join (join C136_0.exactCell C136_1.exactCell) (join C136_2.exactCell C136_3.exactCell))

namespace C137_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (1387/5000) (5549/20000) := middleCell ordered137 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C137_0

namespace C137_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (5549/20000) (111/400) := middleCell ordered137 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C137_1

namespace C137_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (111/400) (5551/20000) := middleCell ordered137 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C137_2

namespace C137_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (5551/20000) (347/1250) := middleCell ordered137 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C137_3

theorem band137 : ExactOn (1387/5000) (347/1250) := (join (join C137_0.exactCell C137_1.exactCell) (join C137_2.exactCell C137_3.exactCell))

namespace C138_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (347/1250) (5553/20000) := middleCell ordered138 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C138_0

namespace C138_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (5553/20000) (2777/10000) := middleCell ordered138 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C138_1

namespace C138_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (2777/10000) (1111/4000) := middleCell ordered138 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C138_2

namespace C138_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks134,reachable134,excChecked,by s27_certificate,by s27_certificate,covered134⟩
theorem exactCell : ExactOn (1111/4000) (1389/5000) := middleCell ordered138 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C138_3

theorem band138 : ExactOn (347/1250) (1389/5000) := (join (join C138_0.exactCell C138_1.exactCell) (join C138_2.exactCell C138_3.exactCell))

namespace C139_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks139,reachable139,excChecked,by s27_certificate,by s27_certificate,covered139⟩
theorem exactCell : ExactOn (1389/5000) (5557/20000) := middleCell ordered139 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C139_0

namespace C139_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks139,reachable139,excChecked,by s27_certificate,by s27_certificate,covered139⟩
theorem exactCell : ExactOn (5557/20000) (2779/10000) := middleCell ordered139 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C139_1

namespace C139_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks139,reachable139,excChecked,by s27_certificate,by s27_certificate,covered139⟩
theorem exactCell : ExactOn (2779/10000) (5559/20000) := middleCell ordered139 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C139_2

namespace C139_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks139,reachable139,excChecked,by s27_certificate,by s27_certificate,covered139⟩
theorem exactCell : ExactOn (5559/20000) (139/500) := middleCell ordered139 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C139_3

theorem band139 : ExactOn (1389/5000) (139/500) := (join (join C139_0.exactCell C139_1.exactCell) (join C139_2.exactCell C139_3.exactCell))

theorem chunk130 : ExactOn (69/250) (139/500) := (join (join (join band130 band131) (join band132 (join band133 band134))) (join (join band135 band136) (join band137 (join band138 band139))))

end Bellman.SO2.S27.InteriorCells
