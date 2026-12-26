import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer45 : TransferBox := ⟨⟨259/1000,162/625⟩,⟨34349653/50000000,687439931/1000000000⟩,⟨⟨133482523/250000000,53415853/100000000⟩,⟨-757958151/1000000000,-94667851/125000000⟩,⟨-131259483/500000000,-130637969/500000000⟩⟩⟩
def ordered45 : OrderedRow := ⟨transfer45,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer46 : TransferBox := ⟨⟨162/625,1297/5000⟩,⟨34327289/50000000,686993081/1000000000⟩,⟨⟨534158329/1000000000,53438671/100000000⟩,⟨-378671519/500000000,-378363731/500000000⟩,⟨-262550191/1000000000,-26130701/100000000⟩⟩⟩
def ordered46 : OrderedRow := ⟨transfer46,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer47 : TransferBox := ⟨⟨1297/5000,649/2500⟩,⟨171524517/250000000,686545801/1000000000⟩,⟨⟨534386509/1000000000,534614833/1000000000⟩,⟨-189181923/250000000,-756111879/1000000000⟩,⟨-262582659/1000000000,-65334831/250000000⟩⟩⟩
def ordered47 : OrderedRow := ⟨transfer47,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer48 : TransferBox := ⟨⟨649/2500,1299/5000⟩,⟨27425997/40000000,686098089/1000000000⟩,⟨⟨66826829/125000000,534842899/1000000000⟩,⟨-756112109/1000000000,-377748031/500000000⟩,⟨-262616369/1000000000,-130686441/500000000⟩⟩⟩
def ordered48 : OrderedRow := ⟨transfer48,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer49 : TransferBox := ⟨⟨1299/5000,13/50⟩,⟨13704027/20000000,342824973/500000000⟩,⟨⟨267421349/500000000,133767727/250000000⟩,⟨-755496291/1000000000,-94360001/125000000⟩,⟨-6566283/25000000,-816899/3125000⟩⟩⟩
def ordered49 : OrderedRow := ⟨transfer49,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
