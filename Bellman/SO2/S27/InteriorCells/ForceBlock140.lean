import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer140 : TransferBox := ⟨⟨139/500,1391/5000⟩,⟨80314711/125000000,128601501/200000000⟩,⟨⟨277684553/500000000,55559249/100000000⟩,⟨-698418889/1000000000,-139555859/200000000⟩,⟨-271009097/1000000000,-134875683/500000000⟩⟩⟩
def ordered140 : OrderedRow := ⟨transfer140,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer141 : TransferBox := ⟨⟨1391/5000,174/625⟩,⟨160506853/250000000,642517709/1000000000⟩,⟨⟨555592289/1000000000,69476953/125000000⟩,⟨-697779523/1000000000,-139427929/200000000⟩,⟨-67789433/250000000,-134949917/500000000⟩⟩⟩
def ordered141 : OrderedRow := ⟨transfer141,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer142 : TransferBox := ⟨⟨174/625,1393/5000⟩,⟨641536657/1000000000,642027433/1000000000⟩,⟨⟨555815423/1000000000,139009677/250000000⟩,⟨-348569937/500000000,-348249857/500000000⟩,⟨-271307599/1000000000,-135024769/500000000⟩⟩⟩
def ordered142 : OrderedRow := ⟨transfer142,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer143 : TransferBox := ⟨⟨1393/5000,697/2500⟩,⟨32052271/50000000,320768339/500000000⟩,⟨⟨556038507/1000000000,556261743/1000000000⟩,⟨-348249971/500000000,-695859497/1000000000⟩,⟨-271458703/1000000000,-135100237/500000000⟩⟩⟩
def ordered143 : OrderedRow := ⟨transfer143,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer144 : TransferBox := ⟨⟨697/2500,279/1000⟩,⟨640553701/1000000000,641045441/1000000000⟩,⟨⟨278130771/500000000,556484729/1000000000⟩,⟨-27834389/40000000,-139043799/200000000⟩,⟨-135805521/500000000,-135176323/500000000⟩⟩⟩
def ordered144 : OrderedRow := ⟨transfer144,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
