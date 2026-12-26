import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer220 : TransferBox := ⟨⟨147/500,1471/5000⟩,⟨601716119/1000000000,150561681/250000000⟩,⟨⟨286537051/500000000,35830861/62500000⟩,⟨-323156291/500000000,-645647887/1000000000⟩,⟨-286814057/1000000000,-14277073/50000000⟩⟩⟩
def ordered220 : OrderedRow := ⟨transfer220,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero220 : ZeroOn (147/500) (1471/5000) := by
  apply zeroOfSearch transfer220 ordered220.checked
  s27_certificate

def transfer221 : TransferBox := ⟨⟨1471/5000,184/625⟩,⟨601184991/1000000000,30085807/50000000⟩,⟨⟨22931743/40000000,114702641/200000000⟩,⟨-322824057/500000000,-644983071/1000000000⟩,⟨-57412399/200000000,-285789187/1000000000⟩⟩⟩
def ordered221 : OrderedRow := ⟨transfer221,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero221 : ZeroOn (1471/5000) (184/625) := by
  apply zeroOfSearch transfer221 ordered221.checked
  s27_certificate

def transfer222 : TransferBox := ⟨⟨184/625,1473/5000⟩,⟨600653319/1000000000,150296253/250000000⟩,⟨⟨143378251/250000000,573732591/1000000000⟩,⟨-644983299/1000000000,-644317907/1000000000⟩,⟨-287311183/1000000000,-286038163/1000000000⟩⟩⟩
def ordered222 : OrderedRow := ⟨transfer222,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero222 : ZeroOn (184/625) (1473/5000) := by
  apply zeroOfSearch transfer222 ordered222.checked
  s27_certificate

def transfer223 : TransferBox := ⟨⟨1473/5000,737/2500⟩,⟨300060551/500000000,30032667/50000000⟩,⟨⟨57373239/100000000,573951933/1000000000⟩,⟨-128863627/200000000,-321826197/500000000⟩,⟨-143780811/500000000,-286288389/1000000000⟩⟩⟩
def ordered223 : OrderedRow := ⟨transfer223,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero223 : ZeroOn (1473/5000) (737/2500) := by
  apply zeroOfSearch transfer223 ordered223.checked
  s27_certificate

def transfer224 : TransferBox := ⟨⟨737/2500,59/200⟩,⟨299794169/500000000,600121123/1000000000⟩,⟨⟨143487933/250000000,574171233/1000000000⟩,⟨-321826311/500000000,-64298653/100000000⟩,⟨-287813313/1000000000,-57307973/200000000⟩⟩⟩
def ordered224 : OrderedRow := ⟨transfer224,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero224 : ZeroOn (737/2500) (59/200) := by
  apply zeroOfSearch transfer224 ordered224.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
