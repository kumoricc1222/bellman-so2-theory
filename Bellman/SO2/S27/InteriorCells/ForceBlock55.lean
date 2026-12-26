import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer55 : TransferBox := ⟨⟨261/1000,653/2500⟩,⟨136500163/200000000,682952009/1000000000⟩,⟨⟨536209899/1000000000,536437769/1000000000⟩,⟨-751796423/1000000000,-751178719/1000000000⟩,⟨-262887091/1000000000,-261642537/1000000000⟩⟩⟩
def ordered55 : OrderedRow := ⟨transfer55,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer56 : TransferBox := ⟨⟨653/2500,1307/5000⟩,⟨85256151/125000000,170625209/250000000⟩,⟨⟨8381837/15625000,268332691/500000000⟩,⟨-187794737/250000000,-375280503/500000000⟩,⟨-32866341/125000000,-130843011/500000000⟩⟩⟩
def ordered56 : OrderedRow := ⟨transfer56,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer57 : TransferBox := ⟨⟨1307/5000,327/1250⟩,⟨681597167/1000000000,682049229/1000000000⟩,⟨⟨536665181/1000000000,268446469/500000000⟩,⟨-187640309/250000000,-46871441/62500000⟩,⟨-65743901/250000000,-261730747/1000000000⟩⟩⟩
def ordered57 : OrderedRow := ⟨transfer57,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer58 : TransferBox := ⟨⟨327/1250,1309/5000⟩,⟨681144691/1000000000,170399297/250000000⟩,⟨⟨536892737/1000000000,268560219/500000000⟩,⟨-149988657/200000000,-749324867/1000000000⟩,⟨-6575543/25000000,-261776711/1000000000⟩⟩⟩
def ordered58 : OrderedRow := ⟨transfer58,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer59 : TransferBox := ⟨⟨1309/5000,131/500⟩,⟨680691779/1000000000,85143089/125000000⟩,⟨⟨537120237/1000000000,537347883/1000000000⟩,⟨-749325097/1000000000,-374353219/500000000⟩,⟨-65767269/250000000,-130911957/500000000⟩⟩⟩
def ordered59 : OrderedRow := ⟨transfer59,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
