import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer210 : TransferBox := ⟨⟨73/250,1461/5000⟩,⟨303498827/500000000,607522873/1000000000⟩,⟨⟨114175393/200000000,285548539/500000000⟩,⟨-326469169/500000000,-65227707/100000000⟩,⟨-56880677/200000000,-14156643/50000000⟩⟩⟩
def ordered210 : OrderedRow := ⟨transfer210,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero210 : ZeroOn (73/250) (1461/5000) := by
  apply zeroOfSearch transfer210 ordered210.checked
  s27_certificate

def transfer211 : TransferBox := ⟨⟨1461/5000,731/2500⟩,⟨7580899/12500000,24279907/40000000⟩,⟨⟨571096877/1000000000,114263389/200000000⟩,⟨-326138649/500000000,-65161569/100000000⟩,⟨-71159709/250000000,-56673621/200000000⟩⟩⟩
def ordered211 : OrderedRow := ⟨transfer211,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero211 : ZeroOn (1461/5000) (731/2500) := by
  apply zeroOfSearch transfer211 ordered211.checked
  s27_certificate

def transfer212 : TransferBox := ⟨⟨731/2500,1463/5000⟩,⟨151486413/250000000,606471941/1000000000⟩,⟨⟨71414593/125000000,571536769/1000000000⟩,⟨-325807959/500000000,-162738493/250000000⟩,⟨-71218883/250000000,-283604599/1000000000⟩⟩⟩
def ordered212 : OrderedRow := ⟨transfer212,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero212 : ZeroOn (731/2500) (1463/5000) := by
  apply zeroOfSearch transfer212 ordered212.checked
  s27_certificate

def transfer213 : TransferBox := ⟨⟨1463/5000,183/625⟩,⟨605418847/1000000000,605945673/1000000000⟩,⟨⟨71442071/125000000,142939137/250000000⟩,⟨-3254771/5000000,-650291913/1000000000⟩,⟨-285113477/1000000000,-141921169/500000000⟩⟩⟩
def ordered213 : OrderedRow := ⟨transfer213,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero213 : ZeroOn (1463/5000) (183/625) := by
  apply zeroOfSearch transfer213 ordered213.checked
  s27_certificate

def transfer214 : TransferBox := ⟨⟨183/625,293/1000⟩,⟨37805719/62500000,151354717/250000000⟩,⟨⟨571756347/1000000000,571976283/1000000000⟩,⟨-32514607/50000000,-649629511/1000000000⟩,⟨-285352671/1000000000,-11363253/40000000⟩⟩⟩
def ordered214 : OrderedRow := ⟨transfer214,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero214 : ZeroOn (183/625) (293/1000) := by
  apply zeroOfSearch transfer214 ordered214.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
