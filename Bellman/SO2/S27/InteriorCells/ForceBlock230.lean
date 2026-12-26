import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer230 : TransferBox := ⟨⟨37/125,1481/5000⟩,⟨596380243/1000000000,298458161/500000000⟩,⟨⟨575266881/1000000000,575486123/1000000000⟩,⟨-319826079/500000000,-159745987/250000000⟩,⟨-28934973/100000000,-28807499/100000000⟩⟩⟩
def ordered230 : OrderedRow := ⟨transfer230,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero230 : ZeroOn (37/125) (1481/5000) := by
  apply zeroOfSearch transfer230 ordered230.checked
  s27_certificate

def transfer231 : TransferBox := ⟨⟨1481/5000,741/2500⟩,⟨37240227/62500000,74547533/125000000⟩,⟨⟨287742961/500000000,575705121/1000000000⟩,⟨-25559367/40000000,-79789451/125000000⟩,⟨-36201273/125000000,-36041903/125000000⟩⟩⟩
def ordered231 : OrderedRow := ⟨transfer231,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero231 : ZeroOn (1481/5000) (741/2500) := by
  apply zeroOfSearch transfer231 ordered231.checked
  s27_certificate

def transfer232 : TransferBox := ⟨⟨741/2500,1483/5000⟩,⟨595306469/1000000000,595843653/1000000000⟩,⟨⟨14392623/25000000,575924077/1000000000⟩,⟨-127663167/200000000,-9963233/15625000⟩,⟨-289871889/1000000000,-36074589/125000000⟩⟩⟩
def ordered232 : OrderedRow := ⟨transfer232,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero232 : ZeroOn (741/2500) (1483/5000) := by
  apply zeroOfSearch transfer232 ordered232.checked
  s27_certificate

def transfer233 : TransferBox := ⟨⟨1483/5000,371/1250⟩,⟨594768751/1000000000,59530649/100000000⟩,⟨⟨143980969/250000000,576142989/1000000000⟩,⟨-31882357/50000000,-318488929/500000000⟩,⟨-290134849/1000000000,-5777189/20000000⟩⟩⟩
def ordered233 : OrderedRow := ⟨transfer233,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero233 : ZeroOn (1483/5000) (371/1250) := by
  apply zeroOfSearch transfer233 ordered233.checked
  s27_certificate

def transfer234 : TransferBox := ⟨⟨371/1250,297/1000⟩,⟨594230479/1000000000,148692193/250000000⟩,⟨⟨144035697/250000000,576361859/1000000000⟩,⟨-127395617/200000000,-127261689/200000000⟩,⟨-290399061/1000000000,-289123443/1000000000⟩⟩⟩
def ordered234 : OrderedRow := ⟨transfer234,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero234 : ZeroOn (371/1250) (297/1000) := by
  apply zeroOfSearch transfer234 ordered234.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
