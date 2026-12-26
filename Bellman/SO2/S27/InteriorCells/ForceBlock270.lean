import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer270 : TransferBox := ⟨⟨38/125,1521/5000⟩,⟨287237729/500000000,575034333/1000000000⟩,⟨⟨583995771/1000000000,584213351/1000000000⟩,⟨-612646213/1000000000,-611963063/1000000000⟩,⟨-18796747/62500000,-299463883/1000000000⟩⟩⟩
def ordered270 : OrderedRow := ⟨transfer270,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero270 : ZeroOn (38/125) (1521/5000) := by
  apply zeroOfSearch transfer270 ordered270.checked
  s27_certificate

def transfer271 : TransferBox := ⟨⟨1521/5000,761/2500⟩,⟨573916017/1000000000,574475479/1000000000⟩,⟨⟨11684263/20000000,584430691/1000000000⟩,⟨-611963289/1000000000,-611279749/1000000000⟩,⟨-301058743/1000000000,-74943607/250000000⟩⟩⟩
def ordered271 : OrderedRow := ⟨transfer271,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero271 : ZeroOn (1521/5000) (761/2500) := by
  apply zeroOfSearch transfer271 ordered271.checked
  s27_certificate

def transfer272 : TransferBox := ⟨⟨761/2500,1523/5000⟩,⟨286677993/500000000,286958019/500000000⟩,⟨⟨58443049/100000000,58464799/100000000⟩,⟨-76409997/125000000,-610596043/1000000000⟩,⟨-753427/2500000,-150043117/500000000⟩⟩⟩
def ordered272 : OrderedRow := ⟨transfer272,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero272 : ZeroOn (761/2500) (1523/5000) := by
  apply zeroOfSearch transfer272 ordered272.checked
  s27_certificate

def transfer273 : TransferBox := ⟨⟨1523/5000,381/1250⟩,⟨114559073/200000000,573356007/1000000000⟩,⟨⟨584647789/1000000000,584865249/1000000000⟩,⟨-610596269/1000000000,-76238993/125000000⟩,⟨-7542103/25000000,-37549913/125000000⟩⟩⟩
def ordered273 : OrderedRow := ⟨transfer273,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero273 : ZeroOn (1523/5000) (381/1250) := by
  apply zeroOfSearch transfer273 ordered273.checked
  s27_certificate

def transfer274 : TransferBox := ⟨⟨381/1250,61/200⟩,⟨71529269/125000000,286397693/500000000⟩,⟨⟨73108131/125000000,146270617/250000000⟩,⟨-60991217/100000000,-609227449/1000000000⟩,⟨-301998707/1000000000,-150356819/500000000⟩⟩⟩
def ordered274 : OrderedRow := ⟨transfer274,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero274 : ZeroOn (381/1250) (61/200) := by
  apply zeroOfSearch transfer274 ordered274.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
