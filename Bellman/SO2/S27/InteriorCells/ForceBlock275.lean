import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer275 : TransferBox := ⟨⟨61/200,763/2500⟩,⟨571672347/1000000000,572234173/1000000000⟩,⟨⟨585082267/1000000000,585299647/1000000000⟩,⟨-152306919/250000000,-3803391/6250000⟩,⟨-151157279/500000000,-150514619/500000000⟩⟩⟩
def ordered275 : OrderedRow := ⟨transfer275,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero275 : ZeroOn (61/200) (763/2500) := by
  apply zeroOfSearch transfer275 ordered275.checked
  s27_certificate

def transfer276 : TransferBox := ⟨⟨763/2500,1527/5000⟩,⟨571109949/1000000000,35729523/62500000⟩,⟨⟨292649723/500000000,292758393/500000000⟩,⟨-608542787/1000000000,-151964319/250000000⟩,⟨-12105267/40000000,-301346101/1000000000⟩⟩⟩
def ordered276 : OrderedRow := ⟨transfer276,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero276 : ZeroOn (763/2500) (1527/5000) := by
  apply zeroOfSearch transfer276 ordered276.checked
  s27_certificate

def transfer277 : TransferBox := ⟨⟨1527/5000,191/625⟩,⟨285273479/500000000,57110997/100000000⟩,⟨⟨117103317/200000000,117146777/200000000⟩,⟨-303928751/500000000,-121434319/200000000⟩,⟨-37868757/125000000,-30166423/100000000⟩⟩⟩
def ordered277 : OrderedRow := ⟨transfer277,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero277 : ZeroOn (1527/5000) (191/625) := by
  apply zeroOfSearch transfer277 ordered277.checked
  s27_certificate

def transfer278 : TransferBox := ⟨⟨191/625,1529/5000⟩,⟨569983371/1000000000,570546979/1000000000⟩,⟨⟨146433421/250000000,18310967/31250000⟩,⟨-303585911/500000000,-151621379/250000000⟩,⟨-37908713/125000000,-150991811/500000000⟩⟩⟩
def ordered278 : OrderedRow := ⟨transfer278,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero278 : ZeroOn (191/625) (1529/5000) := by
  apply zeroOfSearch transfer278 ordered278.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
