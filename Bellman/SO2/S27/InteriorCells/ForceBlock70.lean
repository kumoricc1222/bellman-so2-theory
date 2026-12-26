import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer70 : TransferBox := ⟨⟨33/125,1321/5000⟩,⟨135136181/200000000,676138653/1000000000⟩,⟨⟨269809529/500000000,134961523/250000000⟩,⟨-371254583/500000000,-148377571/200000000⟩,⟨-32958967/125000000,-26242491/100000000⟩⟩⟩
def ordered70 : OrderedRow := ⟨transfer70,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer71 : TransferBox := ⟨⟨1321/5000,661/2500⟩,⟨675222739/1000000000,337840463/500000000⟩,⟨⟨539845891/1000000000,54007287/100000000⟩,⟨-148377617/200000000,-185316633/250000000⟩,⟨-263733949/1000000000,-131243487/500000000⟩⟩⟩
def ordered71 : OrderedRow := ⟨transfer71,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer72 : TransferBox := ⟨⟨661/2500,1323/5000⟩,⟨674764131/1000000000,16880569/25000000⟩,⟨⟨540072669/1000000000,540299593/1000000000⟩,⟨-370633381/500000000,-185161241/250000000⟩,⟨-131898701/500000000,-262550273/1000000000⟩⟩⟩
def ordered72 : OrderedRow := ⟨transfer72,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer73 : TransferBox := ⟨⟨1323/5000,331/1250⟩,⟨674305083/1000000000,84345519/125000000⟩,⟨⟨4221089/7812500,540526261/1000000000⟩,⟨-740645193/1000000000,-46251447/62500000⟩,⟨-263862089/1000000000,-26261481/100000000⟩⟩⟩
def ordered73 : OrderedRow := ⟨transfer73,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer74 : TransferBox := ⟨⟨331/1250,53/200⟩,⟨673845593/1000000000,42144069/62500000⟩,⟨⟨27026303/50000000,4326023/8000000⟩,⟨-370011691/500000000,-92425137/125000000⟩,⟨-131964007/500000000,-262680583/1000000000⟩⟩⟩
def ordered74 : OrderedRow := ⟨transfer74,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
