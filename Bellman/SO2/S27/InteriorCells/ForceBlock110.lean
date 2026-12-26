import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer110 : TransferBox := ⟨⟨34/125,1361/5000⟩,⟨328502943/500000000,657481617/1000000000⟩,⟨⟨548650307/1000000000,274437603/500000000⟩,⟨-717471589/1000000000,-44802511/62500000⟩,⟨-66781003/250000000,-265871081/1000000000⟩⟩⟩
def ordered110 : OrderedRow := ⟨transfer110,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer111 : TransferBox := ⟨⟨1361/5000,681/2500⟩,⟨131305943/200000000,657005907/1000000000⟩,⟨⟨109775001/200000000,549099853/1000000000⟩,⟨-143368081/200000000,-716208727/1000000000⟩,⟨-427577/1600000,-265982537/1000000000⟩⟩⟩
def ordered111 : OrderedRow := ⟨transfer111,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer112 : TransferBox := ⟨⟨681/2500,1363/5000⟩,⟨656053083/1000000000,82066217/125000000⟩,⟨⟨137274913/250000000,17166389/31250000⟩,⟨-179052239/250000000,-357788507/500000000⟩,⟨-267348471/1000000000,-66523807/250000000⟩⟩⟩
def ordered112 : OrderedRow := ⟨transfer112,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer113 : TransferBox := ⟨⟨1363/5000,341/1250⟩,⟨65557599/100000000,41003319/62500000⟩,⟨⟨549324247/1000000000,8586703/15625000⟩,⟨-715577243/1000000000,-357472519/500000000⟩,⟨-5349251/20000000,-266209151/1000000000⟩⟩⟩
def ordered113 : OrderedRow := ⟨transfer113,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer114 : TransferBox := ⟨⟨341/1250,273/1000⟩,⟨131019687/200000000,655576011/1000000000⟩,⟨⟨549548791/1000000000,137443371/250000000⟩,⟨-714945267/1000000000,-178578199/250000000⟩,⟨-133788931/500000000,-266324307/1000000000⟩⟩⟩
def ordered114 : OrderedRow := ⟨transfer114,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
