import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer135 : TransferBox := ⟨⟨277/1000,693/2500⟩,⟨161240471/250000000,20170291/31250000⟩,⟨⟨554252449/1000000000,554476081/1000000000⟩,⟨-350805747/500000000,-350486653/500000000⟩,⟨-5405689/20000000,-269027541/1000000000⟩⟩⟩
def ordered135 : OrderedRow := ⟨transfer135,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer136 : TransferBox := ⟨⟨693/2500,1387/5000⟩,⟨322237/500000,128992381/200000000⟩,⟨⟨13861897/25000000,277349731/500000000⟩,⟨-350486767/500000000,-140067013/200000000⟩,⟨-27042691/100000000,-67292459/250000000⟩⟩⟩
def ordered136 : OrderedRow := ⟨transfer136,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer137 : TransferBox := ⟨⟨1387/5000,347/1250⟩,⟨643985639/1000000000,644474021/1000000000⟩,⟨⟨554699261/1000000000,554922793/1000000000⟩,⟨-350167647/500000000,-139939309/200000000⟩,⟨-54114121/200000000,-269313367/1000000000⟩⟩⟩
def ordered137 : OrderedRow := ⟨transfer137,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer138 : TransferBox := ⟨⟨347/1250,1389/5000⟩,⟨804371/1250000,32199283/50000000⟩,⟨⟨17341331/31250000,22205843/40000000⟩,⟨-699696773/1000000000,-349528871/500000000⟩,⟨-54143107/200000000,-269458133/1000000000⟩⟩⟩
def ordered138 : OrderedRow := ⟨transfer138,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer139 : TransferBox := ⟨⟨1389/5000,139/500⟩,⟨160751871/250000000,643496821/1000000000⟩,⟨⟨277572937/500000000,555369307/1000000000⟩,⟨-699057971/1000000000,-34920933/50000000⟩,⟨-135430849/500000000,-269604133/1000000000⟩⟩⟩
def ordered139 : OrderedRow := ⟨transfer139,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
