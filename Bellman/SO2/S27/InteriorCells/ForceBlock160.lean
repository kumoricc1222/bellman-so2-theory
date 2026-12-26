import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer160 : TransferBox := ⟨⟨141/500,1411/5000⟩,⟨632620103/1000000000,19784989/31250000⟩,⟨⟨111964697/200000000,280022949/500000000⟩,⟨-342788487/500000000,-684931581/1000000000⟩,⟨-274216523/1000000000,-68238851/250000000⟩⟩⟩
def ordered160 : OrderedRow := ⟨transfer160,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer161 : TransferBox := ⟨⟨1411/5000,353/1250⟩,⟨126424017/200000000,158155031/250000000⟩,⟨⟨560045697/1000000000,280134031/500000000⟩,⟨-684931809/1000000000,-684286119/1000000000⟩,⟨-68597469/250000000,-136564291/500000000⟩⟩⟩
def ordered161 : OrderedRow := ⟨transfer161,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer162 : TransferBox := ⟨⟨353/1250,1413/5000⟩,⟨157904893/250000000,316060053/500000000⟩,⟨⟨560267861/1000000000,280245089/500000000⟩,⟨-684286347/1000000000,-341820179/500000000⟩,⟨-137282233/500000000,-273302997/1000000000⟩⟩⟩
def ordered162 : OrderedRow := ⟨transfer162,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer163 : TransferBox := ⟨⟨1413/5000,707/2500⟩,⟨631118563/1000000000,631619593/1000000000⟩,⟨⟨560489977/1000000000,280356123/500000000⟩,⟨-341820293/500000000,-682994297/1000000000⟩,⟨-137370147/500000000,-5469573/20000000⟩⟩⟩
def ordered163 : OrderedRow := ⟨transfer163,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer164 : TransferBox := ⟨⟨707/2500,283/1000⟩,⟨315308529/500000000,78889823/125000000⟩,⟨⟨112142409/200000000,560934267/1000000000⟩,⟨-27319781/40000000,-21323373/31250000⟩,⟨-3436467/12500000,-13682777/50000000⟩⟩⟩
def ordered164 : OrderedRow := ⟨transfer164,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
