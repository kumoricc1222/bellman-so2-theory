import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer205 : TransferBox := ⟨⟨291/1000,182/625⟩,⟨609618317/1000000000,152535219/250000000⟩,⟨⟨284888371/500000000,142499269/250000000⟩,⟨-656238487/1000000000,-655578901/1000000000⟩,⟨-141622421/500000000,-8811729/31250000⟩⟩⟩
def ordered205 : OrderedRow := ⟨transfer205,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero205 : ZeroOn (291/1000) (182/625) := by
  apply zeroOfSearch transfer205 ordered205.checked
  s27_certificate

def transfer206 : TransferBox := ⟨⟨182/625,1457/5000⟩,⟨38068453/62500000,304809169/500000000⟩,⟨⟨182399/320000,114043433/200000000⟩,⟨-81947391/125000000,-654919207/1000000000⟩,⟨-141737029/500000000,-141102171/500000000⟩⟩⟩
def ordered206 : OrderedRow := ⟨transfer206,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero206 : ZeroOn (182/625) (1457/5000) := by
  apply zeroOfSearch transfer206 ordered206.checked
  s27_certificate

def transfer207 : TransferBox := ⟨⟨1457/5000,729/2500⟩,⟨608571649/1000000000,609095269/1000000000⟩,⟨⟨142554241/250000000,57043721/100000000⟩,⟨-327459717/500000000,-327129589/500000000⟩,⟨-283704519/1000000000,-282434603/1000000000⟩⟩⟩
def ordered207 : OrderedRow := ⟨transfer207,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero207 : ZeroOn (1457/5000) (729/2500) := by
  apply zeroOfSearch transfer207 ordered207.checked
  s27_certificate

def transfer208 : TransferBox := ⟨⟨729/2500,1459/5000⟩,⟨608047517/1000000000,60857167/100000000⟩,⟨⟨570437009/1000000000,57065721/100000000⟩,⟨-327129703/500000000,-653598813/1000000000⟩,⟨-70984057/250000000,-70666527/250000000⟩⟩⟩
def ordered208 : OrderedRow := ⟨transfer208,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero208 : ZeroOn (729/2500) (1459/5000) := by
  apply zeroOfSearch transfer208 ordered208.checked
  s27_certificate

def transfer209 : TransferBox := ⟨⟨1459/5000,73/250⟩,⟨151880713/250000000,304023769/500000000⟩,⟨⟨570657009/1000000000,285438583/500000000⟩,⟨-2042497/3125000,-65293811/100000000⟩,⟨-284169183/1000000000,-282898861/1000000000⟩⟩⟩
def ordered209 : OrderedRow := ⟨transfer209,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero209 : ZeroOn (1459/5000) (73/250) := by
  apply zeroOfSearch transfer209 ordered209.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
