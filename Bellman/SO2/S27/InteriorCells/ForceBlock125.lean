import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer125 : TransferBox := ⟨⟨11/40,172/625⟩,⟨649814637/1000000000,650297339/1000000000⟩,⟨⟨552015393/1000000000,276119763/500000000⟩,⟨-11062123/15625000,-353670221/500000000⟩,⟨-268927733/1000000000,-133836219/500000000⟩⟩⟩
def ordered125 : OrderedRow := ⟨transfer125,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer126 : TransferBox := ⟨⟨172/625,1377/5000⟩,⟨324665743/500000000,324907329/500000000⟩,⟨⟨22089573/40000000,552463407/1000000000⟩,⟨-70734067/100000000,-706704967/1000000000⟩,⟨-67264463/250000000,-66950599/250000000⟩⟩⟩
def ordered126 : OrderedRow := ⟨transfer126,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer127 : TransferBox := ⟨⟨1377/5000,689/2500⟩,⟨129769573/200000000,649331507/1000000000⟩,⟨⟨276231603/500000000,276343619/500000000⟩,⟨-176676299/250000000,-706069219/1000000000⟩,⟨-67297301/250000000,-66983397/250000000⟩⟩⟩
def ordered127 : OrderedRow := ⟨transfer127,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer128 : TransferBox := ⟨⟨689/2500,1379/5000⟩,⟨162090943/250000000,324423943/500000000⟩,⟨⟨552687037/1000000000,552911019/1000000000⟩,⟨-88258681/125000000,-176358299/250000000⟩,⟨-269321791/1000000000,-134033007/500000000⟩⟩⟩
def ordered128 : OrderedRow := ⟨transfer128,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer129 : TransferBox := ⟨⟨1379/5000,69/250⟩,⟨647879209/1000000000,648363793/1000000000⟩,⟨⟨276455409/500000000,553134749/1000000000⟩,⟨-44089589/62500000,-704796899/1000000000⟩,⟨-26945561/100000000,-134099837/500000000⟩⟩⟩
def ordered129 : OrderedRow := ⟨transfer129,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
