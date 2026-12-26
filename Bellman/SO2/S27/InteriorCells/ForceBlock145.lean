import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer145 : TransferBox := ⟨⟨279/1000,349/1250⟩,⟨1280123/2000000,320276861/500000000⟩,⟨⟨34780283/62500000,556707667/1000000000⟩,⟨-695219223/1000000000,-694578207/1000000000⟩,⟨-54352923/200000000,-135253027/500000000⟩⟩⟩
def ordered145 : OrderedRow := ⟨transfer145,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer146 : TransferBox := ⟨⟨349/1250,1397/5000⟩,⟨39973051/62500000,640061521/1000000000⟩,⟨⟨278353733/500000000,111386111/200000000⟩,⟨-138915687/200000000,-693937133/1000000000⟩,⟨-4248741/15625000,-54132139/200000000⟩⟩⟩
def ordered146 : OrderedRow := ⟨transfer146,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer147 : TransferBox := ⟨⟨1397/5000,699/2500⟩,⟨9985557/15625000,639568837/1000000000⟩,⟨⟨278465177/500000000,278576697/500000000⟩,⟨-693937361/1000000000,-693295771/1000000000⟩,⟨-272075469/1000000000,-67704143/250000000⟩⟩⟩
def ordered147 : OrderedRow := ⟨transfer147,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer148 : TransferBox := ⟨⟨699/2500,1399/5000⟩,⟨127716399/200000000,639075669/1000000000⟩,⟨⟨557153193/1000000000,111475237/200000000⟩,⟨-693295999/1000000000,-17316353/25000000⟩,⟨-272232749/1000000000,-270973683/1000000000⟩⟩⟩
def ordered148 : OrderedRow := ⟨transfer148,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer149 : TransferBox := ⟨⟨1399/5000,7/25⟩,⟨638087857/1000000000,2494461/3906250⟩,⟨⟨34835999/62500000,557598927/1000000000⟩,⟨-692654349/1000000000,-346006091/500000000⟩,⟨-54478253/200000000,-271132031/1000000000⟩⟩⟩
def ordered149 : OrderedRow := ⟨transfer149,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
