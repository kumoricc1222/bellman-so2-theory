import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer90 : TransferBox := ⟨⟨67/250,1341/5000⟩,⟨666433337/1000000000,26675999/40000000⟩,⟨⟨544145363/1000000000,544371313/1000000000⟩,⟨-730040817/1000000000,-145882911/200000000⟩,⟨-265150901/1000000000,-52780209/200000000⟩⟩⟩
def ordered90 : OrderedRow := ⟨transfer90,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer91 : TransferBox := ⟨⟨1341/5000,671/2500⟩,⟨665966271/1000000000,333216679/500000000⟩,⟨⟨68046389/125000000,544597009/1000000000⟩,⟨-5698553/7812500,-728788271/1000000000⟩,⟨-265237831/1000000000,-263987823/1000000000⟩⟩⟩
def ordered91 : OrderedRow := ⟨transfer91,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer92 : TransferBox := ⟨⟨671/2500,1343/5000⟩,⟨332749377/500000000,166491573/250000000⟩,⟨⟨68074601/125000000,544822651/1000000000⟩,⟨-1457577/2000000,-182040433/250000000⟩,⟨-66331499/250000000,-52815167/200000000⟩⟩⟩
def ordered92 : OrderedRow := ⟨transfer92,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer93 : TransferBox := ⟨⟨1343/5000,168/625⟩,⟨665030787/1000000000,26619951/40000000⟩,⟨⟨10896449/20000000,545048241/1000000000⟩,⟨-728161961/1000000000,-727534941/1000000000⟩,⟨-53083079/200000000,-264165083/1000000000⟩⟩⟩
def ordered93 : OrderedRow := ⟨transfer93,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer94 : TransferBox := ⟨⟨168/625,269/1000⟩,⟨664562369/1000000000,83128851/125000000⟩,⟨⟨13626201/25000000,545273777/1000000000⟩,⟨-72753517/100000000,-90863487/125000000⟩,⟨-265506029/1000000000,-66063891/250000000⟩⟩⟩
def ordered94 : OrderedRow := ⟨transfer94,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
