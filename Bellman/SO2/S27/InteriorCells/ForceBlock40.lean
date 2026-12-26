import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer40 : TransferBox := ⟨⟨129/500,1291/5000⟩,⟨21538219/31250000,68966773/100000000⟩,⟨⟨133197011/250000000,53301677/100000000⟩,⟨-190257549/250000000,-30416641/40000000⟩,⟨-262381479/1000000000,-13056961/50000000⟩⟩⟩
def ordered40 : OrderedRow := ⟨transfer40,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer41 : TransferBox := ⟨⟨1291/5000,323/1250⟩,⟨344388939/500000000,689223029/1000000000⟩,⟨⟨533016569/1000000000,533245237/1000000000⟩,⟨-152083251/200000000,-15196037/20000000⟩,⟨-26240649/100000000,-261164077/1000000000⟩⟩⟩
def ordered41 : OrderedRow := ⟨transfer41,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer42 : TransferBox := ⟨⟨323/1250,1293/5000⟩,⟨688332319/1000000000,688777899/1000000000⟩,⟨⟨133311259/250000000,266736823/500000000⟩,⟨-4748763/6250000,-379593721/500000000⟩,⟨-32804093/125000000,-261190177/1000000000⟩⟩⟩
def ordered42 : OrderedRow := ⟨transfer42,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer43 : TransferBox := ⟨⟨1293/5000,647/2500⟩,⟨687886329/1000000000,34416617/50000000⟩,⟨⟨106694689/200000000,266850999/500000000⟩,⟨-759187671/1000000000,-758572797/1000000000⟩,⟨-131230121/500000000,-3265219/12500000⟩⟩⟩
def ordered43 : OrderedRow := ⟨transfer43,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer44 : TransferBox := ⟨⟨647/2500,259/1000⟩,⟨68743991/100000000,13757727/20000000⟩,⟨⟨533701797/1000000000,533930293/1000000000⟩,⟨-758573027/1000000000,-757957921/1000000000⟩,⟨-131244491/500000000,-65311527/250000000⟩⟩⟩
def ordered44 : OrderedRow := ⟨transfer44,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
