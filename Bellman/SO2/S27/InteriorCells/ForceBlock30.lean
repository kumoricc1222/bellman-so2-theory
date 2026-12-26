import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer30 : TransferBox := ⟨⟨32/125,1281/5000⟩,⟨2774603/4000000,138818239/200000000⟩,⟨⟨530499603/1000000000,530728911/1000000000⟩,⟨-153431361/200000000,-766544959/1000000000⟩,⟨-16387489/62500000,-3261989/12500000⟩⟩⟩
def ordered30 : OrderedRow := ⟨transfer30,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer31 : TransferBox := ⟨⟨1281/5000,641/2500⟩,⟨693209899/1000000000,693650771/1000000000⟩,⟨⟨53072871/100000000,530957959/1000000000⟩,⟨-766545189/1000000000,-765933111/1000000000⟩,⟨-52442477/200000000,-260971523/1000000000⟩⟩⟩
def ordered31 : OrderedRow := ⟨transfer31,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer32 : TransferBox := ⟨⟨641/2500,1283/5000⟩,⟨692768621/1000000000,2166281/3125000⟩,⟨⟨265478879/500000000,132796737/250000000⟩,⟨-765933341/1000000000,-76532103/100000000⟩,⟨-16389137/62500000,-260985173/1000000000⟩⟩⟩
def ordered32 : OrderedRow := ⟨transfer32,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer33 : TransferBox := ⟨⟨1283/5000,321/1250⟩,⟨692326917/1000000000,346384321/500000000⟩,⟨⟨531186747/1000000000,13285397/25000000⟩,⟨-38266063/50000000,-764708719/1000000000⟩,⟨-65560311/250000000,-261000071/1000000000⟩⟩⟩
def ordered33 : OrderedRow := ⟨transfer33,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer34 : TransferBox := ⟨⟨321/1250,257/1000⟩,⟨138376957/200000000,346163469/500000000⟩,⟨⟨531415679/1000000000,33227797/62500000⟩,⟨-764708949/1000000000,-30563847/40000000⟩,⟨-262257543/1000000000,-261016213/1000000000⟩⟩⟩
def ordered34 : OrderedRow := ⟨transfer34,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
