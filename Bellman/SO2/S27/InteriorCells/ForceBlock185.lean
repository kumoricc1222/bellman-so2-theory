import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer185 : TransferBox := ⟨⟨287/1000,359/1250⟩,⟨619969433/1000000000,620481561/1000000000⟩,⟨⟨4416911/7812500,565585849/1000000000⟩,⟨-669356717/1000000000,-133740729/200000000⟩,⟨-69730479/250000000,-6941407/25000000⟩⟩⟩
def ordered185 : OrderedRow := ⟨transfer185,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero185 : ZeroOn (287/1000) (359/1250) := by
  apply zeroOfSearch transfer185 ordered185.checked
  s27_certificate

def transfer186 : TransferBox := ⟨⟨359/1250,1437/5000⟩,⟨619456811/1000000000,309984727/500000000⟩,⟨⟨35349103/62500000,282903421/500000000⟩,⟨-5224249/7812500,-8350631/12500000⟩,⟨-279126253/1000000000,-69465107/250000000⟩⟩⟩
def ordered186 : OrderedRow := ⟨transfer186,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero186 : ZeroOn (359/1250) (1437/5000) := by
  apply zeroOfSearch transfer186 ordered186.checked
  s27_certificate

def transfer187 : TransferBox := ⟨⟨1437/5000,719/2500⟩,⟨154735919/250000000,9679013/15625000⟩,⟨⟨565806641/1000000000,566027789/1000000000⟩,⟨-167012677/250000000,-667396999/1000000000⟩,⟨-279331831/1000000000,-278065819/1000000000⟩⟩⟩
def ordered187 : OrderedRow := ⟨transfer187,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero187 : ZeroOn (1437/5000) (719/2500) := by
  apply zeroOfSearch transfer187 ordered187.checked
  s27_certificate

def transfer188 : TransferBox := ⟨⟨719/2500,1439/5000⟩,⟨24737201/40000000,618943697/1000000000⟩,⟨⟨141506897/250000000,56624869/100000000⟩,⟨-667397227/1000000000,-333371599/500000000⟩,⟨-279538651/1000000000,-278272449/1000000000⟩⟩⟩
def ordered188 : OrderedRow := ⟨transfer188,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero188 : ZeroOn (719/2500) (1439/5000) := by
  apply zeroOfSearch transfer188 ordered188.checked
  s27_certificate

def transfer189 : TransferBox := ⟨⟨1439/5000,36/125⟩,⟨308957929/500000000,309215023/500000000⟩,⟨⟨566248489/1000000000,283234773/500000000⟩,⟨-26669737/40000000,-166522269/250000000⟩,⟨-139873357/500000000,-139240161/500000000⟩⟩⟩
def ordered189 : OrderedRow := ⟨transfer189,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero189 : ZeroOn (1439/5000) (36/125) := by
  apply zeroOfSearch transfer189 ordered189.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
