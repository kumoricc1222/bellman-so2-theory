import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer95 : TransferBox := ⟨⟨269/1000,673/2500⟩,⟨664093499/1000000000,66456239/100000000⟩,⟨⟨68159197/125000000,27274963/50000000⟩,⟨-1163053/1600000,-181570149/250000000⟩,⟨-265597897/1000000000,-264347279/1000000000⟩⟩⟩
def ordered95 : OrderedRow := ⟨transfer95,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer96 : TransferBox := ⟨⟨673/2500,1347/5000⟩,⟨663624177/1000000000,8301169/12500000⟩,⟨⟨545499059/1000000000,54572469/100000000⟩,⟨-29051233/40000000,-725653041/1000000000⟩,⟨-265690999/1000000000,-264440229/1000000000⟩⟩⟩
def ordered96 : OrderedRow := ⟨transfer96,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer97 : TransferBox := ⟨⟨1347/5000,337/1250⟩,⟨331577201/500000000,331812099/500000000⟩,⟨⟨545724489/1000000000,136487517/250000000⟩,⟨-72565327/100000000,-72502523/100000000⟩,⟨-265785337/1000000000,-66133603/250000000⟩⟩⟩
def ordered97 : OrderedRow := ⟨transfer97,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer98 : TransferBox := ⟨⟨337/1250,1349/5000⟩,⟨331342087/500000000,663154423/1000000000⟩,⟨⟨545949867/1000000000,546175393/1000000000⟩,⟨-725025459/1000000000,-724397163/1000000000⟩,⟨-66470227/250000000,-26462983/100000000⟩⟩⟩
def ordered98 : OrderedRow := ⟨transfer98,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer99 : TransferBox := ⟨⟨1349/5000,27/100⟩,⟨165553373/250000000,132536839/200000000⟩,⟨⟨68271899/125000000,109280133/200000000⟩,⟨-45274837/62500000,-723768839/1000000000⟩,⟨-265977713/1000000000,-132363241/500000000⟩⟩⟩
def ordered99 : OrderedRow := ⟨transfer99,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
