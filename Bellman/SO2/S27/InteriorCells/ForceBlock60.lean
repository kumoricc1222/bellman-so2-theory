import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer60 : TransferBox := ⟨⟨131/500,1311/5000⟩,⟨680238431/1000000000,3403459/5000000⟩,⟨⟨268673841/500000000,537575271/1000000000⟩,⟨-187176667/250000000,-74808777/100000000⟩,⟨-32889709/125000000,-130936179/500000000⟩⟩⟩
def ordered60 : OrderedRow := ⟨transfer60,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer61 : TransferBox := ⟨⟨1311/5000,164/625⟩,⟨84973081/125000000,170059613/250000000⟩,⟨⟨53757507/100000000,537802603/1000000000⟩,⟨-93511/125000,-11679201/15625000⟩,⟨-52633501/200000000,-261922041/1000000000⟩⟩⟩
def ordered61 : OrderedRow := ⟨transfer61,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer62 : TransferBox := ⟨⟨164/625,1313/5000⟩,⟨169832607/250000000,679784669/1000000000⟩,⟨⟨268901201/500000000,538029879/1000000000⟩,⟨-747469093/1000000000,-746849717/1000000000⟩,⟨-263218577/1000000000,-130986481/500000000⟩⟩⟩
def ordered62 : OrderedRow := ⟨transfer62,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer63 : TransferBox := ⟨⟨1313/5000,657/2500⟩,⟨678875771/1000000000,679330449/1000000000⟩,⟨⟨269014839/500000000,5382571/10000000⟩,⟨-373424973/500000000,-746230329/1000000000⟩,⟨-263270889/1000000000,-131012561/500000000⟩⟩⟩
def ordered63 : OrderedRow := ⟨transfer63,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer64 : TransferBox := ⟨⟨657/2500,263/1000⟩,⟨678420677/1000000000,42429737/62500000⟩,⟨⟨538256899/1000000000,107696853/200000000⟩,⟨-746230559/1000000000,-745610701/1000000000⟩,⟨-263324439/1000000000,-6551963/25000000⟩⟩⟩
def ordered64 : OrderedRow := ⟨transfer64,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
