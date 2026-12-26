import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer195 : TransferBox := ⟨⟨289/1000,723/2500⟩,⟨614819971/1000000000,615337273/1000000000⟩,⟨⟨28378647/50000000,141948431/250000000⟩,⟨-82851733/125000000,-82769697/125000000⟩,⟨-281021189/1000000000,-139876823/500000000⟩⟩⟩
def ordered195 : OrderedRow := ⟨transfer195,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero195 : ZeroOn (289/1000) (723/2500) := by
  apply zeroOfSearch transfer195 ordered195.checked
  s27_certificate

def transfer196 : TransferBox := ⟨⟨723/2500,1447/5000⟩,⟨76787771/125000000,76852499/125000000⟩,⟨⟨567793523/1000000000,284007131/500000000⟩,⟨-662157803/1000000000,-661501189/1000000000⟩,⟨-140618977/500000000,-34996277/125000000⟩⟩⟩
def ordered196 : OrderedRow := ⟨transfer196,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero196 : ZeroOn (723/2500) (1447/5000) := by
  apply zeroOfSearch transfer196 ordered196.checked
  s27_certificate

def transfer197 : TransferBox := ⟨⟨1447/5000,181/625⟩,⟨306891921/500000000,614302189/1000000000⟩,⟨⟨568014061/1000000000,284117377/500000000⟩,⟨-661501417/1000000000,-165211119/250000000⟩,⟨-281455963/1000000000,-28018803/100000000⟩⟩⟩
def ordered197 : OrderedRow := ⟨transfer197,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero197 : ZeroOn (1447/5000) (181/625) := by
  apply zeroOfSearch transfer197 ordered197.checked
  s27_certificate

def transfer198 : TransferBox := ⟨⟨181/625,1449/5000⟩,⟨613264993/1000000000,613783863/1000000000⟩,⟨⟨568234553/1000000000,284227601/500000000⟩,⟨-660844703/1000000000,-132037487/200000000⟩,⟨-56335043/200000000,-280407087/1000000000⟩⟩⟩
def ordered198 : OrderedRow := ⟨transfer198,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero198 : ZeroOn (181/625) (1449/5000) := by
  apply zeroOfSearch transfer198 ordered198.checked
  s27_certificate

def transfer199 : TransferBox := ⟨⟨1449/5000,29/100⟩,⟨612745619/1000000000,306632507/500000000⟩,⟨⟨568455001/1000000000,142168901/250000000⟩,⟨-660187663/1000000000,-131906013/200000000⟩,⟨-281895713/1000000000,-70156847/250000000⟩⟩⟩
def ordered199 : OrderedRow := ⟨transfer199,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero199 : ZeroOn (1449/5000) (29/100) := by
  apply zeroOfSearch transfer199 ordered199.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
