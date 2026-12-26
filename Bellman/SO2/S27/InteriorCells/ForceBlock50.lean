import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer50 : TransferBox := ⟨⟨13/50,1301/5000⟩,⟨684752343/1000000000,685201371/1000000000⟩,⟨⟨535070707/1000000000,26764943/50000000⟩,⟨-377440119/500000000,-377131859/500000000⟩,⟨-262687513/1000000000,-261443721/1000000000⟩⟩⟩
def ordered50 : OrderedRow := ⟨transfer50,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer51 : TransferBox := ⟨⟨1301/5000,651/2500⟩,⟨85537863/125000000,171188091/250000000⟩,⟨⟨535298659/1000000000,107105351/200000000⟩,⟨-188565987/250000000,-753647193/1000000000⟩,⟨-262724947/1000000000,-130740501/500000000⟩⟩⟩
def ordered51 : OrderedRow := ⟨transfer51,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer52 : TransferBox := ⟨⟨651/2500,1303/5000⟩,⟨85481629/125000000,27372117/40000000⟩,⟨⟨267763277/500000000,535754593/1000000000⟩,⟨-376823711/500000000,-75303043/100000000⟩,⟨-131381811/500000000,-10460781/40000000⟩⟩⟩
def ordered52 : OrderedRow := ⟨transfer52,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer53 : TransferBox := ⟨⟨1303/5000,163/625⟩,⟨683402727/1000000000,683853053/1000000000⟩,⟨⟨66969299/125000000,4287859/8000000⟩,⟨-37651533/50000000,-752413431/1000000000⟩,⟨-262803537/1000000000,-32694911/125000000⟩⟩⟩
def ordered53 : OrderedRow := ⟨transfer53,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer54 : TransferBox := ⟨⟨163/625,261/1000⟩,⟨170737997/250000000,170850687/250000000⟩,⟨⟨267991087/500000000,5362101/10000000⟩,⟨-752413661/1000000000,-375898097/500000000⟩,⟨-131422347/500000000,-65400073/250000000⟩⟩⟩
def ordered54 : OrderedRow := ⟨transfer54,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
