import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer240 : TransferBox := ⟨⟨149/500,1491/5000⟩,⟨29549457/50000000,295765391/500000000⟩,⟨⟨144363843/250000000,144418547/250000000⟩,⟨-63295619/100000000,-632284377/1000000000⟩,⟨-73002669/250000000,-145366859/500000000⟩⟩⟩
def ordered240 : OrderedRow := ⟨transfer240,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero240 : ZeroOn (149/500) (1491/5000) := by
  apply zeroOfSearch transfer240 ordered240.checked
  s27_certificate

def transfer241 : TransferBox := ⟨⟨1491/5000,373/1250⟩,⟨295223479/500000000,590989161/1000000000⟩,⟨⟨577673987/1000000000,288946381/500000000⟩,⟨-158071151/250000000,-631612427/1000000000⟩,⟨-292283671/1000000000,-36375811/125000000⟩⟩⟩
def ordered241 : OrderedRow := ⟨transfer241,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero241 : ZeroOn (1491/5000) (373/1250) := by
  apply zeroOfSearch transfer241 ordered241.checked
  s27_certificate

def transfer242 : TransferBox := ⟨⟨373/1250,1493/5000⟩,⟨589904213/1000000000,590446979/1000000000⟩,⟨⟨577892561/1000000000,289055647/500000000⟩,⟨-315806327/500000000,-63094011/100000000⟩,⟨-292557923/1000000000,-2275629/7812500⟩⟩⟩
def ordered242 : OrderedRow := ⟨transfer242,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero242 : ZeroOn (373/1250) (1493/5000) := by
  apply zeroOfSearch transfer242 ordered242.checked
  s27_certificate

def transfer243 : TransferBox := ⟨⟨1493/5000,747/2500⟩,⟨294680453/500000000,294952117/500000000⟩,⟨⟨578111093/1000000000,578329783/1000000000⟩,⟨-630940337/1000000000,-315133713/500000000⟩,⟨-292833429/1000000000,-18222237/62500000⟩⟩⟩
def ordered243 : OrderedRow := ⟨transfer243,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero243 : ZeroOn (1493/5000) (747/2500) := by
  apply zeroOfSearch transfer243 ordered243.checked
  s27_certificate

def transfer244 : TransferBox := ⟨⟨747/2500,299/1000⟩,⟨117763407/200000000,589360927/1000000000⟩,⟨⟨289164791/500000000,57854823/100000000⟩,⟨-630267653/1000000000,-78699297/125000000⟩,⟨-18319387/62500000,-291832327/1000000000⟩⟩⟩
def ordered244 : OrderedRow := ⟨transfer244,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero244 : ZeroOn (747/2500) (299/1000) := by
  apply zeroOfSearch transfer244 ordered244.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
