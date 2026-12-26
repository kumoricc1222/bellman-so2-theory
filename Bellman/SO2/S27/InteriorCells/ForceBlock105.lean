import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer105 : TransferBox := ⟨⟨271/1000,339/1250⟩,⟨329689921/500000000,659853279/1000000000⟩,⟨⟨547526037/1000000000,136937799/250000000⟩,⟨-36031179/50000000,-28799739/40000000⟩,⟨-266584459/1000000000,-16583269/62500000⟩⟩⟩
def ordered105 : OrderedRow := ⟨transfer105,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer106 : TransferBox := ⟨⟨339/1250,1357/5000⟩,⟨41181623/62500000,659379863/1000000000⟩,⟨⟨109550199/200000000,273988051/500000000⟩,⟨-89999213/125000000,-359681669/500000000⟩,⟨-133344951/500000000,-33179699/125000000⟩⟩⟩
def ordered106 : OrderedRow := ⟨transfer106,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer107 : TransferBox := ⟨⟨1357/5000,679/2500⟩,⟨164607909/250000000,658905989/1000000000⟩,⟨⟨547975901/1000000000,137050239/250000000⟩,⟨-719363567/1000000000,-718732941/1000000000⟩,⟨-266796579/1000000000,-53108823/200000000⟩⟩⟩
def ordered107 : OrderedRow := ⟨transfer107,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer108 : TransferBox := ⟨⟨679/2500,1359/5000⟩,⟨328978423/500000000,658431657/1000000000⟩,⟨⟨109640151/200000000,274212879/500000000⟩,⟨-718733169/1000000000,-359051141/500000000⟩,⟨-266904489/1000000000,-26565187/100000000⟩⟩⟩
def ordered108 : OrderedRow := ⟨transfer108,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer109 : TransferBox := ⟨⟨1359/5000,34/125⟩,⟨164370399/250000000,657956867/1000000000⟩,⟨⟨548425557/1000000000,137162627/250000000⟩,⟨-718102511/1000000000,-1121049/1562500⟩,⟨-133506817/500000000,-265760859/1000000000⟩⟩⟩
def ordered109 : OrderedRow := ⟨transfer109,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
