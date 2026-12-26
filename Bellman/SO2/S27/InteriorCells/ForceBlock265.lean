import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer265 : TransferBox := ⟨⟨303/1000,379/1250⟩,⟨577263857/1000000000,288909901/500000000⟩,⟨⟨582908269/1000000000,583126051/1000000000⟩,⟨-77006873/125000000,-615373779/1000000000⟩,⟨-299212943/1000000000,-29793011/100000000⟩⟩⟩
def ordered265 : OrderedRow := ⟨transfer265,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero265 : ZeroOn (303/1000) (379/1250) := by
  apply zeroOfSearch transfer265 ordered265.checked
  s27_certificate

def transfer266 : TransferBox := ⟨⟨379/1250,1517/5000⟩,⟨576707349/1000000000,288631939/500000000⟩,⟨⟨11662517/20000000,72917949/125000000⟩,⟨-307687003/500000000,-307346207/500000000⟩,⟨-149758709/500000000,-14911717/50000000⟩⟩⟩
def ordered266 : OrderedRow := ⟨transfer266,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero266 : ZeroOn (379/1250) (1517/5000) := by
  apply zeroOfSearch transfer266 ordered266.checked
  s27_certificate

def transfer267 : TransferBox := ⟨⟨1517/5000,759/2500⟩,⟨36009391/62500000,57670737/100000000⟩,⟨⟨583343391/1000000000,145890273/250000000⟩,⟨-614692641/1000000000,-614010661/1000000000⟩,⟨-74955789/250000000,-37317479/125000000⟩⟩⟩
def ordered267 : OrderedRow := ⟨transfer267,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero267 : ZeroOn (1517/5000) (759/2500) := by
  apply zeroOfSearch transfer267 ordered267.checked
  s27_certificate

def transfer268 : TransferBox := ⟨⟨759/2500,1519/5000⟩,⟨575592577/1000000000,576150277/1000000000⟩,⟨⟨583560891/1000000000,72972319/125000000⟩,⟨-614010887/1000000000,-306664259/500000000⟩,⟨-150065079/500000000,-298846587/1000000000⟩⟩⟩
def ordered268 : OrderedRow := ⟨transfer268,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero268 : ZeroOn (759/2500) (1519/5000) := by
  apply zeroOfSearch transfer268 ordered268.checked
  s27_certificate

def transfer269 : TransferBox := ⟨⟨1519/5000,38/125⟩,⟨71879289/125000000,287796299/500000000⟩,⟨⟨583778351/1000000000,145998993/250000000⟩,⟨-122665749/200000000,-612645987/1000000000⟩,⟨-150219211/500000000,-74788651/250000000⟩⟩⟩
def ordered269 : OrderedRow := ⟨transfer269,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero269 : ZeroOn (1519/5000) (38/125) := by
  apply zeroOfSearch transfer269 ordered269.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
