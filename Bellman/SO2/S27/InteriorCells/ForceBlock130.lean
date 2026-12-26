import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer130 : TransferBox := ⟨⟨69/250,1381/5000⟩,⟨161848543/250000000,64787923/100000000⟩,⟨⟨138283637/250000000,553358429/1000000000⟩,⟨-88099641/125000000,-352080163/500000000⟩,⟨-53918133/200000000,-134167283/500000000⟩⟩⟩
def ordered130 : OrderedRow := ⟨transfer130,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer131 : TransferBox := ⟨⟨1381/5000,691/2500⟩,⟨646908663/1000000000,647394193/1000000000⟩,⟨⟨138339557/250000000,553582059/1000000000⟩,⟨-352080277/500000000,-703523477/1000000000⟩,⟨-134863477/500000000,-134235347/500000000⟩⟩⟩
def ordered131 : OrderedRow := ⟨transfer131,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer132 : TransferBox := ⟨⟨691/2500,1383/5000⟩,⟨16160567/25000000,161727171/250000000⟩,⟨⟨276790929/500000000,13845141/25000000⟩,⟨-140704741/200000000,-702886351/1000000000⟩,⟨-269864477/1000000000,-134304027/500000000⟩⟩⟩
def ordered132 : OrderedRow := ⟨transfer132,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer133 : TransferBox := ⟨⟨1383/5000,173/625⟩,⟨645936223/1000000000,646422701/1000000000⟩,⟨⟨553805439/1000000000,55402917/100000000⟩,⟨-702886579/1000000000,-702248947/1000000000⟩,⟨-135001617/500000000,-268746649/1000000000⟩⟩⟩
def ordered133 : OrderedRow := ⟨transfer133,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer134 : TransferBox := ⟨⟨173/625,277/1000⟩,⟨645449291/1000000000,161484061/250000000⟩,⟨⟨554028969/1000000000,11085053/20000000⟩,⟨-87781147/125000000,-140322253/200000000⟩,⟨-10805729/40000000,-134443239/500000000⟩⟩⟩
def ordered134 : OrderedRow := ⟨transfer134,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
