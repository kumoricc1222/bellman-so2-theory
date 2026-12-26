import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer100 : TransferBox := ⟨⟨27/100,1351/5000⟩,⟨165435589/250000000,662213513/1000000000⟩,⟨⟨34150029/62500000,136656471/250000000⟩,⟨-180942267/250000000,-361570129/500000000⟩,⟨-266075753/1000000000,-16551523/62500000⟩⟩⟩
def ordered100 : OrderedRow := ⟨transfer100,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer101 : TransferBox := ⟨⟨1351/5000,169/625⟩,⟨132254153/200000000,661742377/1000000000⟩,⟨⟨546625683/1000000000,546851051/1000000000⟩,⟨-723140487/1000000000,-722511419/1000000000⟩,⟨-133087513/500000000,-8278859/31250000⟩⟩⟩
def ordered101 : OrderedRow := ⟨transfer101,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer102 : TransferBox := ⟨⟨169/625,1353/5000⟩,⟨660798719/1000000000,330635393/500000000⟩,⟨⟨10937017/20000000,273538083/500000000⟩,⟨-22578489/31250000,-360941161/500000000⟩,⟨-266275533/1000000000,-265023841/1000000000⟩⟩⟩
def ordered102 : OrderedRow := ⟨transfer102,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer103 : TransferBox := ⟨⟨1353/5000,677/2500⟩,⟨660326217/1000000000,33039937/50000000⟩,⟨⟨109415193/200000000,136825307/250000000⟩,⟨-721882551/1000000000,-721252967/1000000000⟩,⟨-133188637/500000000,-66281357/250000000⟩⟩⟩
def ordered103 : OrderedRow := ⟨transfer103,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer104 : TransferBox := ⟨⟨677/2500,271/1000⟩,⟨329926629/500000000,330163119/500000000⟩,⟨⟨547301027/1000000000,273763119/500000000⟩,⟨-144250639/200000000,-720623351/1000000000⟩,⟨-266480249/1000000000,-265228249/1000000000⟩⟩⟩
def ordered104 : OrderedRow := ⟨transfer104,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
