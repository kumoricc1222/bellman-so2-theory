import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer215 : TransferBox := ⟨⟨293/1000,733/2500⟩,⟨75545453/125000000,24195661/40000000⟩,⟨⟨285988041/500000000,22887839/40000000⟩,⟨-324814869/500000000,-40560423/62500000⟩,⟨-285593113/1000000000,-284321561/1000000000⟩⟩⟩
def ordered215 : OrderedRow := ⟨transfer215,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero215 : ZeroOn (293/1000) (733/2500) := by
  apply zeroOfSearch transfer215 ordered215.checked
  s27_certificate

def transfer216 : TransferBox := ⟨⟨733/2500,1467/5000⟩,⟨150958801/250000000,120872729/200000000⟩,⟨⟨286097887/500000000,286207811/500000000⟩,⟨-162241749/250000000,-648303681/1000000000⟩,⟨-71458701/250000000,-284563043/1000000000⟩⟩⟩
def ordered216 : OrderedRow := ⟨transfer216,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero216 : ZeroOn (733/2500) (1467/5000) := by
  apply zeroOfSearch transfer216 ordered216.checked
  s27_certificate

def transfer217 : TransferBox := ⟨⟨1467/5000,367/1250⟩,⟨120661249/200000000,24153409/40000000⟩,⟨⟨572415421/1000000000,286317613/500000000⟩,⟨-648303909/1000000000,-647640251/1000000000⟩,⟨-286077743/1000000000,-11392231/40000000⟩⟩⟩
def ordered217 : OrderedRow := ⟨transfer217,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero217 : ZeroOn (1467/5000) (367/1250) := by
  apply zeroOfSearch transfer217 ordered217.checked
  s27_certificate

def transfer218 : TransferBox := ⟨⟨367/1250,1469/5000⟩,⟨120555349/200000000,301653133/500000000⟩,⟨⟨22905401/40000000,286427393/500000000⟩,⟨-647640479/1000000000,-161744119/250000000⟩,⟨-286321931/1000000000,-142524877/500000000⟩⟩⟩
def ordered218 : OrderedRow := ⟨transfer218,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero218 : ZeroOn (367/1250) (1469/5000) := by
  apply zeroOfSearch transfer218 ordered218.checked
  s27_certificate

def transfer219 : TransferBox := ⟨⟨1469/5000,147/500⟩,⟨602246703/1000000000,301388383/500000000⟩,⟨⟨114570917/200000000,573074303/1000000000⟩,⟨-646976703/1000000000,-129262471/200000000⟩,⟨-28656737/100000000,-142647491/500000000⟩⟩⟩
def ordered219 : OrderedRow := ⟨transfer219,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero219 : ZeroOn (1469/5000) (147/500) := by
  apply zeroOfSearch transfer219 ordered219.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
