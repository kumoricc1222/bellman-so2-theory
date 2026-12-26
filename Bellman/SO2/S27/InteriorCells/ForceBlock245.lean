import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer245 : TransferBox := ⟨⟨299/1000,187/625⟩,⟨294136299/500000000,18400533/31250000⟩,⟨⟨578548029/1000000000,144691659/250000000⟩,⟨-629594603/1000000000,-125784191/200000000⟩,⟨-293388213/1000000000,-146055059/500000000⟩⟩⟩
def ordered245 : OrderedRow := ⟨transfer245,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero245 : ZeroOn (299/1000) (187/625) := by
  apply zeroOfSearch transfer245 ordered245.checked
  s27_certificate

def transfer246 : TransferBox := ⟨⟨187/625,1497/5000⟩,⟨587727597/1000000000,588272619/1000000000⟩,⟨⟨115753287/200000000,115797/200000⟩,⟨-314460591/500000000,-314123583/500000000⟩,⟨-9177109/31250000,-146194583/500000000⟩⟩⟩
def ordered246 : OrderedRow := ⟨transfer246,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero246 : ZeroOn (187/625) (1497/5000) := by
  apply zeroOfSearch transfer246 ordered246.checked
  s27_certificate

def transfer247 : TransferBox := ⟨⟨1497/5000,749/2500⟩,⟨146795507/250000000,293863809/500000000⟩,⟨⟨578984799/1000000000,289601661/500000000⟩,⟨-628247393/1000000000,-313786503/500000000⟩,⟨-293948023/1000000000,-292669469/1000000000⟩⟩⟩
def ordered247 : OrderedRow := ⟨transfer247,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero247 : ZeroOn (1497/5000) (749/2500) := by
  apply zeroOfSearch transfer247 ordered247.checked
  s27_certificate

def transfer248 : TransferBox := ⟨⟨749/2500,1499/5000⟩,⟨146658973/250000000,587182049/1000000000⟩,⟨⟨579203121/1000000000,289710801/500000000⟩,⟨-627573233/1000000000,-25075939/40000000⟩,⟨-147114907/500000000,-29295103/100000000⟩⟩⟩
def ordered248 : OrderedRow := ⟨transfer248,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero248 : ZeroOn (749/2500) (1499/5000) := by
  apply zeroOfSearch transfer248 ordered248.checked
  s27_certificate

def transfer249 : TransferBox := ⟨⟨1499/5000,3/10⟩,⟨586089187/1000000000,586635913/1000000000⟩,⟨⟨579421401/1000000000,579639841/1000000000⟩,⟨-313449351/500000000,-626223571/1000000000⟩,⟨-9203527/31250000,-293233847/1000000000⟩⟩⟩
def ordered249 : OrderedRow := ⟨transfer249,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero249 : ZeroOn (1499/5000) (3/10) := by
  apply zeroOfSearch transfer249 ordered249.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
