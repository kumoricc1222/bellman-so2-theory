import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer255 : TransferBox := ⟨⟨301/1000,753/2500⟩,⟨58279697/100000000,291673563/500000000⟩,⟨⟨580730211/1000000000,290474201/500000000⟩,⟨-622843667/1000000000,-124433257/200000000⟩,⟨-29623759/100000000,-73739291/250000000⟩⟩⟩
def ordered255 : OrderedRow := ⟨transfer255,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero255 : ZeroOn (301/1000) (753/2500) := by
  apply zeroOfSearch transfer255 ordered255.checked
  s27_certificate

def transfer256 : TransferBox := ⟨⟨753/2500,1507/5000⟩,⟨29112313/50000000,582796991/1000000000⟩,⟨⟨580948201/1000000000,581166351/1000000000⟩,⟨-38885407/62500000,-621488751/1000000000⟩,⟨-74132363/250000000,-295248789/1000000000⟩⟩⟩
def ordered256 : OrderedRow := ⟨transfer256,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero256 : ZeroOn (753/2500) (1507/5000) := by
  apply zeroOfSearch transfer256 ordered256.checked
  s27_certificate

def transfer257 : TransferBox := ⟨⟨1507/5000,377/1250⟩,⟨23267799/40000000,582246281/1000000000⟩,⟨⟨11623323/20000000,581384259/1000000000⟩,⟨-310744489/500000000,-310405419/500000000⟩,⟨-148411287/500000000,-147770837/500000000⟩⟩⟩
def ordered257 : OrderedRow := ⟨transfer257,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero257 : ZeroOn (1507/5000) (377/1250) := by
  apply zeroOfSearch transfer257 ordered257.checked
  s27_certificate

def transfer258 : TransferBox := ⟨⟨377/1250,1509/5000⟩,⟨581143113/1000000000,145423749/250000000⟩,⟨⟨290692029/500000000,290801063/500000000⟩,⟨-124162213/200000000,-124026509/200000000⟩,⟨-74279239/250000000,-295835817/1000000000⟩⟩⟩
def ordered258 : OrderedRow := ⟨transfer258,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero258 : ZeroOn (377/1250) (1509/5000) := by
  apply zeroOfSearch transfer258 ordered258.checked
  s27_certificate

def transfer259 : TransferBox := ⟨⟨1509/5000,151/500⟩,⟨290295337/500000000,290571567/500000000⟩,⟨⟨23264077/40000000,36363747/62500000⟩,⟨-155033193/250000000,-38715867/62500000⟩,⟨-148706299/500000000,-14806561/50000000⟩⟩⟩
def ordered259 : OrderedRow := ⟨transfer259,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero259 : ZeroOn (1509/5000) (151/500) := by
  apply zeroOfSearch transfer259 ordered259.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
