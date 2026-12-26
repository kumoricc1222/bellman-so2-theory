import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer235 : TransferBox := ⟨⟨297/1000,743/2500⟩,⟨593691651/1000000000,1188461/2000000⟩,⟨⟨288180829/500000000,576580687/1000000000⟩,⟨-9942323/15625000,-39727417/62500000⟩,⟨-290664527/1000000000,-289388687/1000000000⟩⟩⟩
def ordered235 : OrderedRow := ⟨transfer235,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero235 : ZeroOn (297/1000) (743/2500) := by
  apply zeroOfSearch transfer235 ordered235.checked
  s27_certificate

def transfer236 : TransferBox := ⟨⟨743/2500,1487/5000⟩,⟨296576133/500000000,74211459/125000000⟩,⟨⟨288290243/500000000,36049967/62500000⟩,⟨-635638899/1000000000,-317484269/500000000⟩,⟨-290931247/1000000000,-57931037/200000000⟩⟩⟩
def ordered236 : OrderedRow := ⟨transfer236,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero236 : ZeroOn (743/2500) (1487/5000) := by
  apply zeroOfSearch transfer236 ordered236.checked
  s27_certificate

def transfer237 : TransferBox := ⟨⟨1487/5000,186/625⟩,⟨592612323/1000000000,593152287/1000000000⟩,⟨⟨576799271/1000000000,115403643/200000000⟩,⟨-126993753/200000000,-317149021/500000000⟩,⟨-145599611/500000000,-289922937/1000000000⟩⟩⟩
def ordered237 : OrderedRow := ⟨transfer237,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero237 : ZeroOn (1487/5000) (186/625) := by
  apply zeroOfSearch transfer237 ordered237.checked
  s27_certificate

def transfer238 : TransferBox := ⟨⟨186/625,1489/5000⟩,⟨296035911/500000000,74076543/125000000⟩,⟨⟨288509007/500000000,115447383/200000000⟩,⟨-634298269/1000000000,-126725437/200000000⟩,⟨-291468451/1000000000,-36273993/125000000⟩⟩⟩
def ordered238 : OrderedRow := ⟨transfer238,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero238 : ZeroOn (186/625) (1489/5000) := by
  apply zeroOfSearch transfer238 ordered238.checked
  s27_certificate

def transfer239 : TransferBox := ⟨⟨1489/5000,149/500⟩,⟨591530761/1000000000,592071843/1000000000⟩,⟨⟨288618357/500000000,577455573/1000000000⟩,⟨-158406853/250000000,-632955963/1000000000⟩,⟨-36467367/125000000,-290462203/1000000000⟩⟩⟩
def ordered239 : OrderedRow := ⟨transfer239,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero239 : ZeroOn (1489/5000) (149/500) := by
  apply zeroOfSearch transfer239 ordered239.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
