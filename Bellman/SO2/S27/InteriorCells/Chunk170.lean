import Bellman.SO2.S27.InteriorCells.ForceBlock170
import Bellman.SO2.S27.InteriorCells.ForceBlock175
import Bellman.SO2.S27.InteriorGates.Band170
import Bellman.SO2.S27.InteriorGates.Band171
import Bellman.SO2.S27.InteriorGates.Band172
import Bellman.SO2.S27.InteriorGates.Band173
import Bellman.SO2.S27.InteriorGates.Band174
import Bellman.SO2.S27.InteriorGates.Band175
import Bellman.SO2.S27.InteriorGates.Band176
import Bellman.SO2.S27.InteriorGates.Band177
import Bellman.SO2.S27.InteriorGates.Band178
import Bellman.SO2.S27.InteriorGates.Band179
import Bellman.SO2.S27.RefinementTables.T165
import Bellman.SO2.S27.RefinementTables.T171
import Bellman.SO2.S27.RefinementTables.T174
import Bellman.SO2.S27.RefinementTables.T178

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace C170_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (71/250) (11361/40000) := middleCell ordered170 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C170_0

namespace C170_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11361/40000) (5681/20000) := middleCell ordered170 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C170_1

namespace C170_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (5681/20000) (11363/40000) := middleCell ordered170 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C170_2

namespace C170_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11363/40000) (2841/10000) := middleCell ordered170 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C170_3

namespace C170_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (2841/10000) (2273/8000) := middleCell ordered170 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C170_4

namespace C170_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (2273/8000) (5683/20000) := middleCell ordered170 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C170_5

namespace C170_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (5683/20000) (11367/40000) := middleCell ordered170 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C170_6

namespace C170_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks165,reachable165,excChecked,by s27_certificate,by s27_certificate,covered165⟩
theorem exactCell : ExactOn (11367/40000) (1421/5000) := middleCell ordered170 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C170_7

theorem band170 : ExactOn (71/250) (1421/5000) := (join (join (join C170_0.exactCell C170_1.exactCell) (join C170_2.exactCell C170_3.exactCell)) (join (join C170_4.exactCell C170_5.exactCell) (join C170_6.exactCell C170_7.exactCell)))

namespace C171_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (1421/5000) (22737/80000) := middleCell ordered171 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C171_0

namespace C171_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (22737/80000) (11369/40000) := middleCell ordered171 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C171_1

namespace C171_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (11369/40000) (22739/80000) := middleCell ordered171 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C171_2

namespace C171_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (22739/80000) (1137/4000) := middleCell ordered171 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C171_3

namespace C171_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (1137/4000) (11371/40000) := middleCell ordered171 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C171_4

namespace C171_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (11371/40000) (2843/10000) := middleCell ordered171 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C171_5

namespace C171_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (2843/10000) (11373/40000) := middleCell ordered171 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C171_6

namespace C171_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (11373/40000) (5687/20000) := middleCell ordered171 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C171_7

namespace C171_8
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (5687/20000) (91/320) := middleCell ordered171 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C171_8

namespace C171_9
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (91/320) (711/2500) := middleCell ordered171 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C171_9

theorem band171 : ExactOn (1421/5000) (711/2500) := (join (join (join C171_0.exactCell C171_1.exactCell) (join C171_2.exactCell (join C171_3.exactCell C171_4.exactCell))) (join (join C171_5.exactCell C171_6.exactCell) (join C171_7.exactCell (join C171_8.exactCell C171_9.exactCell))))

namespace C172_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (711/2500) (22753/80000) := middleCell ordered172 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C172_0

namespace C172_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (22753/80000) (11377/40000) := middleCell ordered172 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C172_1

namespace C172_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (11377/40000) (4551/16000) := middleCell ordered172 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C172_2

namespace C172_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (4551/16000) (5689/20000) := middleCell ordered172 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C172_3

namespace C172_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (5689/20000) (11379/40000) := middleCell ordered172 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C172_4

namespace C172_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (11379/40000) (569/2000) := middleCell ordered172 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C172_5

namespace C172_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (569/2000) (11381/40000) := middleCell ordered172 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C172_6

namespace C172_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (11381/40000) (5691/20000) := middleCell ordered172 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C172_7

namespace C172_8
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (5691/20000) (11383/40000) := middleCell ordered172 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C172_8

namespace C172_9
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (11383/40000) (1423/5000) := middleCell ordered172 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C172_9

theorem band172 : ExactOn (711/2500) (1423/5000) := (join (join (join C172_0.exactCell C172_1.exactCell) (join C172_2.exactCell (join C172_3.exactCell C172_4.exactCell))) (join (join C172_5.exactCell C172_6.exactCell) (join C172_7.exactCell (join C172_8.exactCell C172_9.exactCell))))

namespace C173_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (1423/5000) (22769/80000) := middleCell ordered173 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C173_0

namespace C173_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (22769/80000) (2277/8000) := middleCell ordered173 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C173_1

namespace C173_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (2277/8000) (22771/80000) := middleCell ordered173 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C173_2

namespace C173_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (22771/80000) (5693/20000) := middleCell ordered173 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C173_3

namespace C173_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (5693/20000) (22773/80000) := middleCell ordered173 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C173_4

namespace C173_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (22773/80000) (11387/40000) := middleCell ordered173 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C173_5

namespace C173_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (11387/40000) (2847/10000) := middleCell ordered173 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C173_6

namespace C173_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (2847/10000) (11389/40000) := middleCell ordered173 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C173_7

namespace C173_8
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (11389/40000) (1139/4000) := middleCell ordered173 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C173_8

namespace C173_9
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (1139/4000) (11391/40000) := middleCell ordered173 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C173_9

namespace C173_10
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks171,reachable171,excChecked,by s27_certificate,by s27_certificate,covered171⟩
theorem exactCell : ExactOn (11391/40000) (178/625) := middleCell ordered173 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C173_10

theorem band173 : ExactOn (1423/5000) (178/625) := (join (join (join C173_0.exactCell C173_1.exactCell) (join C173_2.exactCell (join C173_3.exactCell C173_4.exactCell))) (join (join C173_5.exactCell (join C173_6.exactCell C173_7.exactCell)) (join C173_8.exactCell (join C173_9.exactCell C173_10.exactCell))))

namespace C174_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (178/625) (4557/16000) := middleCell ordered174 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C174_0

namespace C174_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (4557/16000) (11393/40000) := middleCell ordered174 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C174_1

namespace C174_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (11393/40000) (22787/80000) := middleCell ordered174 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C174_2

namespace C174_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22787/80000) (5697/20000) := middleCell ordered174 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C174_3

namespace C174_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (5697/20000) (22789/80000) := middleCell ordered174 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C174_4

namespace C174_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22789/80000) (2279/8000) := middleCell ordered174 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C174_5

namespace C174_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (2279/8000) (22791/80000) := middleCell ordered174 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C174_6

namespace C174_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22791/80000) (2849/10000) := middleCell ordered174 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C174_7

namespace C174_8
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (2849/10000) (11397/40000) := middleCell ordered174 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C174_8

namespace C174_9
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (11397/40000) (4559/16000) := middleCell ordered174 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C174_9

namespace C174_10
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (4559/16000) (5699/20000) := middleCell ordered174 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C174_10

namespace C174_11
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (5699/20000) (22797/80000) := middleCell ordered174 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C174_11

namespace C174_12
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22797/80000) (11399/40000) := middleCell ordered174 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C174_12

namespace C174_13
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (11399/40000) (22799/80000) := middleCell ordered174 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C174_13

namespace C174_14
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22799/80000) (57/200) := middleCell ordered174 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C174_14

theorem band174 : ExactOn (178/625) (57/200) := (join (join (join C174_0.exactCell (join C174_1.exactCell C174_2.exactCell)) (join (join C174_3.exactCell C174_4.exactCell) (join C174_5.exactCell C174_6.exactCell))) (join (join (join C174_7.exactCell C174_8.exactCell) (join C174_9.exactCell C174_10.exactCell)) (join (join C174_11.exactCell C174_12.exactCell) (join C174_13.exactCell C174_14.exactCell))))

namespace C175_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (57/200) (22801/80000) := middleCell ordered175 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C175_0

namespace C175_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22801/80000) (11401/40000) := middleCell ordered175 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C175_1

namespace C175_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (11401/40000) (22803/80000) := middleCell ordered175 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C175_2

namespace C175_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22803/80000) (5701/20000) := middleCell ordered175 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C175_3

namespace C175_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (5701/20000) (4561/16000) := middleCell ordered175 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C175_4

namespace C175_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (4561/16000) (11403/40000) := middleCell ordered175 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C175_5

namespace C175_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (11403/40000) (22807/80000) := middleCell ordered175 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C175_6

namespace C175_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22807/80000) (2851/10000) := middleCell ordered175 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C175_7

namespace C175_8
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (2851/10000) (22809/80000) := middleCell ordered175 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C175_8

namespace C175_9
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22809/80000) (2281/8000) := middleCell ordered175 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C175_9

namespace C175_10
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (2281/8000) (22811/80000) := middleCell ordered175 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C175_10

namespace C175_11
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22811/80000) (5703/20000) := middleCell ordered175 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C175_11

namespace C175_12
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (5703/20000) (22813/80000) := middleCell ordered175 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C175_12

namespace C175_13
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22813/80000) (11407/40000) := middleCell ordered175 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C175_13

namespace C175_14
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (11407/40000) (4563/16000) := middleCell ordered175 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C175_14

namespace C175_15
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (4563/16000) (713/2500) := middleCell ordered175 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C175_15

theorem band175 : ExactOn (57/200) (713/2500) := (join (join (join (join C175_0.exactCell C175_1.exactCell) (join C175_2.exactCell C175_3.exactCell)) (join (join C175_4.exactCell C175_5.exactCell) (join C175_6.exactCell C175_7.exactCell))) (join (join (join C175_8.exactCell C175_9.exactCell) (join C175_10.exactCell C175_11.exactCell)) (join (join C175_12.exactCell C175_13.exactCell) (join C175_14.exactCell C175_15.exactCell))))

namespace C176_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (713/2500) (22817/80000) := middleCell ordered176 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C176_0

namespace C176_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22817/80000) (11409/40000) := middleCell ordered176 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C176_1

namespace C176_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (11409/40000) (22819/80000) := middleCell ordered176 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C176_2

namespace C176_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22819/80000) (1141/4000) := middleCell ordered176 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C176_3

namespace C176_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (1141/4000) (22821/80000) := middleCell ordered176 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C176_4

namespace C176_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22821/80000) (11411/40000) := middleCell ordered176 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C176_5

namespace C176_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (11411/40000) (22823/80000) := middleCell ordered176 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C176_6

namespace C176_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22823/80000) (2853/10000) := middleCell ordered176 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C176_7

namespace C176_8
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (2853/10000) (913/3200) := middleCell ordered176 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C176_8

namespace C176_9
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (913/3200) (11413/40000) := middleCell ordered176 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C176_9

namespace C176_10
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (11413/40000) (22827/80000) := middleCell ordered176 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C176_10

namespace C176_11
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22827/80000) (5707/20000) := middleCell ordered176 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C176_11

namespace C176_12
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (5707/20000) (22829/80000) := middleCell ordered176 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C176_12

namespace C176_13
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22829/80000) (2283/8000) := middleCell ordered176 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C176_13

namespace C176_14
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (2283/8000) (22831/80000) := middleCell ordered176 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C176_14

namespace C176_15
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22831/80000) (1427/5000) := middleCell ordered176 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C176_15

theorem band176 : ExactOn (713/2500) (1427/5000) := (join (join (join (join C176_0.exactCell C176_1.exactCell) (join C176_2.exactCell C176_3.exactCell)) (join (join C176_4.exactCell C176_5.exactCell) (join C176_6.exactCell C176_7.exactCell))) (join (join (join C176_8.exactCell C176_9.exactCell) (join C176_10.exactCell C176_11.exactCell)) (join (join C176_12.exactCell C176_13.exactCell) (join C176_14.exactCell C176_15.exactCell))))

namespace C177_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (1427/5000) (22833/80000) := middleCell ordered177 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C177_0

namespace C177_1
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22833/80000) (11417/40000) := middleCell ordered177 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C177_1

namespace C177_2
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (11417/40000) (4567/16000) := middleCell ordered177 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C177_2

namespace C177_3
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (4567/16000) (5709/20000) := middleCell ordered177 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C177_3

namespace C177_4
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (5709/20000) (22837/80000) := middleCell ordered177 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C177_4

namespace C177_5
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22837/80000) (11419/40000) := middleCell ordered177 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C177_5

namespace C177_6
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (11419/40000) (22839/80000) := middleCell ordered177 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C177_6

namespace C177_7
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22839/80000) (571/2000) := middleCell ordered177 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C177_7

namespace C177_8
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (571/2000) (22841/80000) := middleCell ordered177 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C177_8

namespace C177_9
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22841/80000) (11421/40000) := middleCell ordered177 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C177_9

namespace C177_10
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (11421/40000) (22843/80000) := middleCell ordered177 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C177_10

namespace C177_11
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22843/80000) (5711/20000) := middleCell ordered177 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C177_11

namespace C177_12
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (5711/20000) (4569/16000) := middleCell ordered177 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C177_12

namespace C177_13
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (4569/16000) (11423/40000) := middleCell ordered177 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C177_13

namespace C177_14
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (11423/40000) (22847/80000) := middleCell ordered177 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C177_14

namespace C177_15
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor false := ⟨row,excGates,masks174,reachable174,excChecked,by s27_certificate,by s27_certificate,covered174⟩
theorem exactCell : ExactOn (22847/80000) (357/1250) := middleCell ordered177 false common exceptional rfl (by decide +kernel) (by decide +kernel) (fun h => by cases h)
end C177_15

theorem band177 : ExactOn (1427/5000) (357/1250) := (join (join (join (join C177_0.exactCell C177_1.exactCell) (join C177_2.exactCell C177_3.exactCell)) (join (join C177_4.exactCell C177_5.exactCell) (join C177_6.exactCell C177_7.exactCell))) (join (join (join C177_8.exactCell C177_9.exactCell) (join C177_10.exactCell C177_11.exactCell)) (join (join C177_12.exactCell C177_13.exactCell) (join C177_14.exactCell C177_15.exactCell))))

namespace C178_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks178,reachable178,excChecked,by s27_certificate,by s27_certificate,covered178⟩
theorem exactCell : ExactOn (357/1250) (2857/10000) := middleCell ordered178 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero178)
end C178_0

theorem band178 : ExactOn (357/1250) (2857/10000) := C178_0.exactCell

namespace C179_0
private def common : CommonCertificate := commonCert row commonGates commonChecked (by s27_certificate)
private def exceptional : RefinementCertificateFor true := ⟨row,excGates,masks178,reachable178,excChecked,by s27_certificate,by s27_certificate,covered178⟩
theorem exactCell : ExactOn (2857/10000) (1429/5000) := middleCell ordered178 true common exceptional rfl (by decide +kernel) (by decide +kernel) (fun _ => zero178)
end C179_0

theorem band179 : ExactOn (2857/10000) (1429/5000) := C179_0.exactCell

theorem chunk170 : ExactOn (71/250) (1429/5000) := (join (join (join band170 band171) (join band172 (join band173 band174))) (join (join band175 band176) (join band177 (join band178 band179))))

end Bellman.SO2.S27.InteriorCells
