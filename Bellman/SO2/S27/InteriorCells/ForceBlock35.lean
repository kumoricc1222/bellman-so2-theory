import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer35 : TransferBox := ⟨⟨257/1000,643/2500⟩,⟨345721113/500000000,345942403/500000000⟩,⟨⟨531644551/1000000000,531873567/1000000000⟩,⟨-152819281/200000000,-763483399/1000000000⟩,⟨-262275087/1000000000,-130516801/500000000⟩⟩⟩
def ordered35 : OrderedRow := ⟨transfer35,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer36 : TransferBox := ⟨⟨643/2500,1287/5000⟩,⟨690999239/1000000000,691442247/1000000000⟩,⟨⟨265936683/500000000,133025581/250000000⟩,⟨-763483629/1000000000,-76287039/100000000⟩,⟨-65573469/250000000,-52210447/200000000⟩⟩⟩
def ordered36 : OrderedRow := ⟨transfer36,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer37 : TransferBox := ⟨⟨1287/5000,161/625⟩,⟨43159739/62500000,34549963/50000000⟩,⟨⟨532102123/1000000000,266165511/500000000⟩,⟨-38143531/50000000,-762257149/1000000000⟩,⟨-26231391/100000000,-52214423/200000000⟩⟩⟩
def ordered37 : OrderedRow := ⟨transfer37,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer38 : TransferBox := ⟨⟨161/625,1289/5000⟩,⟨690111981/1000000000,138111169/200000000⟩,⟨⟨532330821/1000000000,266279831/500000000⟩,⟨-762257379/1000000000,-380821837/500000000⟩,⟨-262335189/1000000000,-261093239/1000000000⟩⟩⟩
def ordered38 : OrderedRow := ⟨transfer38,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer39 : TransferBox := ⟨⟨1289/5000,129/500⟩,⟨689667709/1000000000,345056001/500000000⟩,⟨⟨532559461/1000000000,106557649/200000000⟩,⟨-5950343/7812500,-380514983/500000000⟩,⟨-16397357/62500000,-261115607/1000000000⟩⟩⟩
def ordered39 : OrderedRow := ⟨transfer39,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
