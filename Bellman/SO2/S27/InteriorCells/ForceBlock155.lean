import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer155 : TransferBox := ⟨⟨281/1000,703/2500⟩,⟨317556399/500000000,635609883/1000000000⟩,⟨⟨558711709/1000000000,558934361/1000000000⟩,⟨-688798357/1000000000,-688154443/1000000000⟩,⟨-273368313/1000000000,-272108059/1000000000⟩⟩⟩
def ordered155 : OrderedRow := ⟨transfer155,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer156 : TransferBox := ⟨⟨703/2500,1407/5000⟩,⟨317307621/500000000,635112819/1000000000⟩,⟨⟨6986677/12500000,111831353/200000000⟩,⟨-688154671/1000000000,-687510461/1000000000⟩,⟨-273535483/1000000000,-136137527/500000000⟩⟩⟩
def ordered156 : OrderedRow := ⟨transfer156,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer157 : TransferBox := ⟨⟨1407/5000,176/625⟩,⟨158529299/250000000,634615263/1000000000⟩,⟨⟨139789141/250000000,6992239/12500000⟩,⟨-687510689/1000000000,-137373237/200000000⟩,⟨-273703887/1000000000,-34055411/125000000⟩⟩⟩
def ordered157 : OrderedRow := ⟨transfer157,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer158 : TransferBox := ⟨⟨176/625,1409/5000⟩,⟨316809329/500000000,634117217/1000000000⟩,⟨⟨559378919/1000000000,559601427/1000000000⟩,⟨-686866413/1000000000,-343110807/500000000⟩,⟨-273873529/1000000000,-68153189/250000000⟩⟩⟩
def ordered158 : OrderedRow := ⟨transfer158,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer159 : TransferBox := ⟨⟨1409/5000,141/500⟩,⟨633119627/1000000000,633618679/1000000000⟩,⟨⟨279800613/500000000,279911843/500000000⟩,⟨-343110921/500000000,-342788373/500000000⟩,⟨-34255551/125000000,-272783461/1000000000⟩⟩⟩
def ordered159 : OrderedRow := ⟨transfer159,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
