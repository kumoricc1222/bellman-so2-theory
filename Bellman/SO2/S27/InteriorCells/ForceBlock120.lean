import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer120 : TransferBox := ⟨⟨137/500,1371/5000⟩,⟨652223359/1000000000,326351861/500000000⟩,⟨⟨22035799/40000000,551119361/1000000000⟩,⟨-177786953/250000000,-88814217/125000000⟩,⟨-268295649/1000000000,-267041149/1000000000⟩⟩⟩
def ordered120 : OrderedRow := ⟨transfer120,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer121 : TransferBox := ⟨⟨1371/5000,343/1250⟩,⟨13034851/20000000,32611169/50000000⟩,⟨⟨13777979/25000000,68917937/125000000⟩,⟨-142102793/200000000,-709879619/1000000000⟩,⟨-134209799/500000000,-267164939/1000000000⟩⟩⟩
def ordered121 : OrderedRow := ⟨transfer121,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer122 : TransferBox := ⟨⟨343/1250,1373/5000⟩,⟨325630637/500000000,651742571/1000000000⟩,⟨⟨110268659/200000000,551567579/1000000000⟩,⟨-709879847/1000000000,-709245231/1000000000⟩,⟨-268544781/1000000000,-66822491/250000000⟩⟩⟩
def ordered122 : OrderedRow := ⟨transfer122,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer123 : TransferBox := ⟨⟨1373/5000,687/2500⟩,⟨65077953/100000000,130252259/200000000⟩,⟨⟨275783689/500000000,137947903/250000000⟩,⟨-35462273/50000000,-708610573/1000000000⟩,⟨-268671199/1000000000,-133708111/500000000⟩⟩⟩
def ordered123 : OrderedRow := ⟨transfer123,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer124 : TransferBox := ⟨⟨687/2500,11/40⟩,⟨325148659/500000000,650779551/1000000000⟩,⟨⟨551791411/1000000000,276007797/500000000⟩,⟨-354305401/500000000,-707975643/1000000000⟩,⟨-268798849/1000000000,-267543713/1000000000⟩⟩⟩
def ordered124 : OrderedRow := ⟨transfer124,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
