import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer170 : TransferBox := ⟨⟨71/250,1421/5000⟩,⟨627597563/1000000000,628102083/1000000000⟩,⟨⟨562043459/1000000000,562265397/1000000000⟩,⟨-84888979/125000000,-678463427/1000000000⟩,⟨-1104023/4000000,-17171429/62500000⟩⟩⟩
def ordered170 : OrderedRow := ⟨transfer170,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer171 : TransferBox := ⟨⟨1421/5000,711/2500⟩,⟨313546281/500000000,39224849/62500000⟩,⟨⟨140566299/250000000,562487087/1000000000⟩,⟨-135692731/200000000,-677814943/1000000000⟩,⟨-276191483/1000000000,-137464209/500000000⟩⟩⟩
def ordered171 : OrderedRow := ⟨transfer171,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer172 : TransferBox := ⟨⟨711/2500,1423/5000⟩,⟨626587059/1000000000,627092583/1000000000⟩,⟨⟨281243443/500000000,56270873/100000000⟩,⟨-677815171/1000000000,-338583077/500000000⟩,⟨-55275691/200000000,-27511521/100000000⟩⟩⟩
def ordered172 : OrderedRow := ⟨transfer172,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer173 : TransferBox := ⟨⟨1423/5000,178/625⟩,⟨626081053/1000000000,15664677/25000000⟩,⟨⟨562708529/1000000000,281465163/500000000⟩,⟨-338583191/500000000,-338258529/500000000⟩,⟨-138283333/500000000,-275303241/1000000000⟩⟩⟩
def ordered173 : OrderedRow := ⟨transfer173,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer174 : TransferBox := ⟨⟨178/625,57/200⟩,⟨312787271/500000000,313040537/500000000⟩,⟨⟨4503441/8000000,901043/1600000⟩,⟨-338258643/500000000,-168966913/250000000⟩,⟨-276756117/1000000000,-275492509/1000000000⟩⟩⟩
def ordered174 : OrderedRow := ⟨transfer174,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
