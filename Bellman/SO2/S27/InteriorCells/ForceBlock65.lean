import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer65 : TransferBox := ⟨⟨263/1000,329/1250⟩,⟨135593029/200000000,339210349/500000000⟩,⟨⟨16827627/31250000,269355687/500000000⟩,⟨-745610931/1000000000,-46561927/62500000⟩,⟨-263379227/1000000000,-262133157/1000000000⟩⟩⟩
def ordered65 : OrderedRow := ⟨transfer65,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer66 : TransferBox := ⟨⟨329/1250,1317/5000⟩,⟨27100367/40000000,338982583/500000000⟩,⟨⟨538711173/1000000000,538938429/1000000000⟩,⟨-372495531/500000000,-744370721/1000000000⟩,⟨-263435253/1000000000,-32773629/125000000⟩⟩⟩
def ordered66 : OrderedRow := ⟨transfer66,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer67 : TransferBox := ⟨⟨1317/5000,659/2500⟩,⟨338526383/500000000,169377299/250000000⟩,⟨⟨134734557/250000000,539165427/1000000000⟩,⟨-744370951/1000000000,-23242199/31250000⟩,⟨-131746259/500000000,-52449229/200000000⟩⟩⟩
def ordered67 : OrderedRow := ⟨transfer67,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer68 : TransferBox := ⟨⟨659/2500,1319/5000⟩,⟨676595919/1000000000,677052787/1000000000⟩,⟨⟨269582613/500000000,539392371/1000000000⟩,⟨-371875299/500000000,-371564887/500000000⟩,⟨-263551019/1000000000,-16394031/62500000⟩⟩⟩
def ordered68 : OrderedRow := ⟨transfer68,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer69 : TransferBox := ⟨⟨1319/5000,33/125⟩,⟨84517329/125000000,33829797/50000000⟩,⟨⟨53939217/100000000,539619259/1000000000⟩,⟨-743130003/1000000000,-92813617/125000000⟩,⟨-263610759/1000000000,-65591021/250000000⟩⟩⟩
def ordered69 : OrderedRow := ⟨transfer69,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
