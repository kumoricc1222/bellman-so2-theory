import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer80 : TransferBox := ⟨⟨133/500,1331/5000⟩,⟨671079357/1000000000,671541527/1000000000⟩,⟨⟨541884923/1000000000,542111411/1000000000⟩,⟨-368143679/500000000,-367831797/500000000⟩,⟨-264349527/1000000000,-65775297/250000000⟩⟩⟩
def ordered80 : OrderedRow := ⟨transfer80,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer81 : TransferBox := ⟨⟨1331/5000,333/1250⟩,⟨167654191/250000000,335539689/500000000⟩,⟨⟨54211121/100000000,542337643/1000000000⟩,⟨-735663823/1000000000,-735039813/1000000000⟩,⟨-52884821/200000000,-4112119/15625000⟩⟩⟩
def ordered81 : OrderedRow := ⟨transfer81,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer82 : TransferBox := ⟨⟨333/1250,1333/5000⟩,⟨335076863/500000000,134123357/200000000⟩,⟨⟨271168721/500000000,271281911/500000000⟩,⟨-367520021/500000000,-734415783/1000000000⟩,⟨-264499919/1000000000,-131625639/500000000⟩⟩⟩
def ordered82 : OrderedRow := ⟨transfer82,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer83 : TransferBox := ⟨⟨1333/5000,667/2500⟩,⟨334845121/500000000,670153747/1000000000⟩,⟨⟨542563621/1000000000,271394973/500000000⟩,⟨-734416013/1000000000,-146758301/200000000⟩,⟨-264576969/1000000000,-16458011/62500000⟩⟩⟩
def ordered83 : OrderedRow := ⟨transfer83,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer84 : TransferBox := ⟨⟨667/2500,267/1000⟩,⟨83653289/125000000,669690263/1000000000⟩,⟨⟨108557949/200000000,543016017/1000000000⟩,⟨-366895867/500000000,-733166977/1000000000⟩,⟨-132327627/500000000,-263406309/1000000000⟩⟩⟩
def ordered84 : OrderedRow := ⟨transfer84,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
