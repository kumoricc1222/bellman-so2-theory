import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer260 : TransferBox := ⟨⟨151/500,1511/5000⟩,⟨72504707/125000000,116118139/200000000⟩,⟨⟨581819751/1000000000,582037737/1000000000⟩,⟨-619454099/1000000000,-19336713/31250000⟩,⟨-148854751/500000000,-296427883/1000000000⟩⟩⟩
def ordered260 : OrderedRow := ⟨transfer260,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero260 : ZeroOn (151/500) (1511/5000) := by
  apply zeroOfSearch transfer260 ordered260.checked
  s27_certificate

def transfer261 : TransferBox := ⟨⟨1511/5000,189/625⟩,⟨289742029/500000000,580037677/1000000000⟩,⟨⟨18188673/31250000,291127741/500000000⟩,⟨-618775043/1000000000,-618095377/1000000000⟩,⟨-298007667/1000000000,-148362903/500000000⟩⟩⟩
def ordered261 : OrderedRow := ⟨transfer261,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero261 : ZeroOn (1511/5000) (189/625) := by
  apply zeroOfSearch transfer261 ordered261.checked
  s27_certificate

def transfer262 : TransferBox := ⟨⟨189/625,1513/5000⟩,⟨578929881/1000000000,579484079/1000000000⟩,⟨⟨582255281/1000000000,116494637/200000000⟩,⟨-154523901/250000000,-154353889/250000000⟩,⟨-298307093/1000000000,-297024991/1000000000⟩⟩⟩
def ordered262 : OrderedRow := ⟨transfer262,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero262 : ZeroOn (189/625) (1513/5000) := by
  apply zeroOfSearch transfer262 ordered262.checked
  s27_certificate

def transfer263 : TransferBox := ⟨⟨1513/5000,757/2500⟩,⟨289187561/500000000,289464951/500000000⟩,⟨⟨72809123/125000000,18209089/31250000⟩,⟨-617415783/1000000000,-616735349/1000000000⟩,⟨-298607781/1000000000,-74331359/250000000⟩⟩⟩
def ordered263 : OrderedRow := ⟨transfer263,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero263 : ZeroOn (1513/5000) (757/2500) := by
  apply zeroOfSearch transfer263 ordered263.checked
  s27_certificate

def transfer264 : TransferBox := ⟨⟨757/2500,303/1000⟩,⟨577819781/1000000000,578375143/1000000000⟩,⟨⟨582690647/1000000000,58290847/100000000⟩,⟨-77091947/125000000,-616054757/1000000000⟩,⟨-298909731/1000000000,-148813571/500000000⟩⟩⟩
def ordered264 : OrderedRow := ⟨transfer264,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero264 : ZeroOn (757/2500) (303/1000) := by
  apply zeroOfSearch transfer264 ordered264.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
