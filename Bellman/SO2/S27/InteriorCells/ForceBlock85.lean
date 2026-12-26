import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer85 : TransferBox := ⟨⟨267/1000,167/625⟩,⟨41797621/62500000,669226333/1000000000⟩,⟨⟨67876977/125000000,271621017/500000000⟩,⟨-733167207/1000000000,-732542201/1000000000⟩,⟨-264734773/1000000000,-131742839/500000000⟩⟩⟩
def ordered85 : OrderedRow := ⟨transfer85,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer86 : TransferBox := ⟨⟨167/625,1337/5000⟩,⟨83537139/125000000,668761957/1000000000⟩,⟨⟨543241833/1000000000,543467997/1000000000⟩,⟨-73254243/100000000,-365958587/500000000⟩,⟨-264815529/1000000000,-263566281/1000000000⟩⟩⟩
def ordered86 : OrderedRow := ⟨transfer86,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer87 : TransferBox := ⟨⟨1337/5000,669/2500⟩,⟨667831841/1000000000,668297133/1000000000⟩,⟨⟨135866949/250000000,271846953/500000000⟩,⟨-731917403/1000000000,-91411487/125000000⟩,⟨-264897519/1000000000,-6591203/25000000⟩⟩⟩
def ordered87 : OrderedRow := ⟨transfer87,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer88 : TransferBox := ⟨⟨669/2500,1339/5000⟩,⟨333683061/500000000,333915931/500000000⟩,⟨⟨108738741/200000000,271959881/500000000⟩,⟨-5850337/8000000,-5708331/7812500⟩,⟨-52996149/200000000,-131865597/500000000⟩⟩⟩
def ordered88 : OrderedRow := ⟨transfer88,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer89 : TransferBox := ⟨⟨1339/5000,67/250⟩,⟨333449977/500000000,667366143/1000000000⟩,⟨⟨543919561/1000000000,136036391/250000000⟩,⟨-730666597/1000000000,-730040587/1000000000⟩,⟨-132532603/500000000,-131907751/500000000⟩⟩⟩
def ordered89 : OrderedRow := ⟨transfer89,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
