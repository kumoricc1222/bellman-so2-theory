import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer115 : TransferBox := ⟨⟨273/1000,683/2500⟩,⟨2557111/3906250,81887307/125000000⟩,⟨⟨549773283/1000000000,137499481/250000000⟩,⟨-28572521/40000000,-713680287/1000000000⟩,⟨-267694409/1000000000,-266440697/1000000000⟩⟩⟩
def ordered115 : OrderedRow := ⟨transfer115,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer116 : TransferBox := ⟨⟨683/2500,1367/5000⟩,⟨327070967/500000000,654620437/1000000000⟩,⟨⟨549997723/1000000000,275111157/500000000⟩,⟨-178420129/250000000,-713047513/1000000000⟩,⟨-26781219/100000000,-266558321/1000000000⟩⟩⟩
def ordered116 : OrderedRow := ⟨transfer116,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer117 : TransferBox := ⟨⟨1367/5000,171/625⟩,⟨163415747/250000000,130828391/200000000⟩,⟨⟨550222113/1000000000,137611663/250000000⟩,⟨-713047741/1000000000,-712414471/1000000000⟩,⟨-66982801/250000000,-133338589/500000000⟩⟩⟩
def ordered117 : OrderedRow := ⟨transfer117,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer118 : TransferBox := ⟨⟨171/625,1369/5000⟩,⟨653183577/1000000000,653663009/1000000000⟩,⟨⟨550446451/1000000000,27533547/50000000⟩,⟨-7124147/10000000,-711781161/1000000000⟩,⟨-67012863/250000000,-66699317/250000000⟩⟩⟩
def ordered118 : OrderedRow := ⟨transfer118,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer119 : TransferBox := ⟨⟨1369/5000,137/500⟩,⟨652703701/1000000000,326591799/500000000⟩,⟨⟨550670739/1000000000,68861897/125000000⟩,⟨-71178139/100000000,-711147583/1000000000⟩,⟨-268172933/1000000000,-4170603/15625000⟩⟩⟩
def ordered119 : OrderedRow := ⟨transfer119,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
