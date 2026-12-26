import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer200 : TransferBox := ⟨⟨29/100,1451/5000⟩,⟨15305643/25000000,15318641/25000000⟩,⟨⟨568675403/1000000000,568895961/1000000000⟩,⟨-659530293/1000000000,-329436183/500000000⟩,⟨-56423491/200000000,-280848933/1000000000⟩⟩⟩
def ordered200 : OrderedRow := ⟨transfer200,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero200 : ZeroOn (29/100) (1451/5000) := by
  apply zeroOfSearch transfer200 ordered200.checked
  s27_certificate

def transfer201 : TransferBox := ⟨⟨1451/5000,363/1250⟩,⟨122341059/200000000,612225741/1000000000⟩,⟨⟨7111197/12500000,284558137/500000000⟩,⟨-329436297/500000000,-658214337/1000000000⟩,⟨-282340441/1000000000,-281071723/1000000000⟩⟩⟩
def ordered201 : OrderedRow := ⟨transfer201,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero201 : ZeroOn (1451/5000) (363/1250) := by
  apply zeroOfSearch transfer201 ordered201.checked
  s27_certificate

def transfer202 : TransferBox := ⟨⟨363/1250,1453/5000⟩,⟨611184343/1000000000,152926329/250000000⟩,⟨⟨569116073/1000000000,569336541/1000000000⟩,⟨-131642913/200000000,-657555977/1000000000⟩,⟨-282564673/1000000000,-281295757/1000000000⟩⟩⟩
def ordered202 : OrderedRow := ⟨transfer202,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero202 : ZeroOn (363/1250) (1453/5000) := by
  apply zeroOfSearch transfer202 ordered202.checked
  s27_certificate

def transfer203 : TransferBox := ⟨⟨1453/5000,727/2500⟩,⟨610662863/1000000000,152796091/250000000⟩,⟨⟨28466817/50000000,142389191/250000000⟩,⟨-164389051/250000000,-164224321/250000000⟩,⟨-282790151/1000000000,-56304207/200000000⟩⟩⟩
def ordered203 : OrderedRow := ⟨transfer203,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero203 : ZeroOn (1453/5000) (727/2500) := by
  apply zeroOfSearch transfer203 ordered203.checked
  s27_certificate

def transfer204 : TransferBox := ⟨⟨727/2500,291/1000⟩,⟨122028171/200000000,152665721/250000000⟩,⟨⟨569556563/1000000000,569776943/1000000000⟩,⟨-82112189/125000000,-32811913/50000000⟩,⟨-283016873/1000000000,-281747559/1000000000⟩⟩⟩
def ordered204 : OrderedRow := ⟨transfer204,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero204 : ZeroOn (727/2500) (291/1000) := by
  apply zeroOfSearch transfer204 ordered204.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
