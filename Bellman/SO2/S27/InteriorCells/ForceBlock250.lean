import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer250 : TransferBox := ⟨⟨3/10,1501/5000⟩,⟨585541913/1000000000,73261151/125000000⟩,⟨⟨14490991/25000000,289929019/500000000⟩,⟨-313111899/500000000,-312774147/500000000⟩,⟨-73699293/250000000,-146758961/500000000⟩⟩⟩
def ordered250 : OrderedRow := ⟨transfer250,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero250 : ZeroOn (3/10) (1501/5000) := by
  apply zeroOfSearch transfer250 ordered250.checked
  s27_certificate

def transfer251 : TransferBox := ⟨⟨1501/5000,751/2500⟩,⟨584994069/1000000000,292770967/500000000⟩,⟨⟨579857837/1000000000,290038097/500000000⟩,⟨-625548521/1000000000,-156218161/250000000⟩,⟨-295082737/1000000000,-146901627/500000000⟩⟩⟩
def ordered251 : OrderedRow := ⟨transfer251,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero251 : ZeroOn (1501/5000) (751/2500) := by
  apply zeroOfSearch transfer251 ordered251.checked
  s27_certificate

def transfer252 : TransferBox := ⟨⟨751/2500,1503/5000⟩,⟨584445653/1000000000,58499409/100000000⟩,⟨⟨580075993/1000000000,145073577/250000000⟩,⟨-624872871/1000000000,-624196619/1000000000⟩,⟨-147684781/500000000,-73522461/250000000⟩⟩⟩
def ordered252 : OrderedRow := ⟨transfer252,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero252 : ZeroOn (751/2500) (1503/5000) := by
  apply zeroOfSearch transfer252 ordered252.checked
  s27_certificate

def transfer253 : TransferBox := ⟨⟨1503/5000,188/625⟩,⟨116779333/200000000,292222837/500000000⟩,⟨⟨580294107/1000000000,580512381/1000000000⟩,⟨-124839369/200000000,-623520217/1000000000⟩,⟨-147828823/500000000,-294377693/1000000000⟩⟩⟩
def ordered253 : OrderedRow := ⟨transfer253,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero253 : ZeroOn (1503/5000) (188/625) := by
  apply zeroOfSearch transfer253 ordered253.checked
  s27_certificate

def transfer254 : TransferBox := ⟨⟨188/625,301/1000⟩,⟨116669421/200000000,291948343/500000000⟩,⟨⟨29025609/50000000,145182603/250000000⟩,⟨-155880111/250000000,-7785543/12500000⟩,⟨-295946987/1000000000,-736667/2500000⟩⟩⟩
def ordered254 : OrderedRow := ⟨transfer254,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero254 : ZeroOn (188/625) (301/1000) := by
  apply zeroOfSearch transfer254 ordered254.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
