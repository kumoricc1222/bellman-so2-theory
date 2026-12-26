import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer165 : TransferBox := ⟨⟨283/1000,177/625⟩,⟨39382191/62500000,630617079/1000000000⟩,⟨⟨280467033/500000000,7014453/12500000⟩,⟨-170587041/250000000,-340850637/500000000⟩,⟨-275095663/1000000000,-273833667/1000000000⟩⟩⟩
def ordered165 : OrderedRow := ⟨transfer165,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer166 : TransferBox := ⟨⟨177/625,1417/5000⟩,⟨629612557/1000000000,630115077/1000000000⟩,⟨⟨561156039/1000000000,280689083/500000000⟩,⟨-340850751/500000000,-85131789/125000000⟩,⟨-275275203/1000000000,-274013031/1000000000⟩⟩⟩
def ordered166 : OrderedRow := ⟨transfer166,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer167 : TransferBox := ⟨⟨1417/5000,709/2500⟩,⟨314554779/500000000,314806289/500000000⟩,⟨⟨112275593/200000000,112320009/200000000⟩,⟨-34052727/50000000,-340203523/500000000⟩,⟨-137727991/500000000,-274193631/1000000000⟩⟩⟩
def ordered167 : OrderedRow := ⟨transfer167,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer168 : TransferBox := ⟨⟨709/2500,1419/5000⟩,⟨31430303/50000000,629109579/1000000000⟩,⟨⟨140399961/250000000,140455469/250000000⟩,⟨-340203637/500000000,-679759477/1000000000⟩,⟨-137819/500000,-274375471/1000000000⟩⟩⟩
def ordered168 : OrderedRow := ⟨transfer168,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer169 : TransferBox := ⟨⟨1419/5000,71/250⟩,⟨314051031/500000000,628606081/1000000000⟩,⟨⟨22472867/40000000,28102183/50000000⟩,⟨-135951941/200000000,-169777901/250000000⟩,⟨-34477657/125000000,-274558549/1000000000⟩⟩⟩
def ordered169 : OrderedRow := ⟨transfer169,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
