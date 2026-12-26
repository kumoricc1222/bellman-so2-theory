import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer190 : TransferBox := ⟨⟨36/125,1441/5000⟩,⟨308700587/500000000,617915879/1000000000⟩,⟨⟨113293869/200000000,141672589/250000000⟩,⟨-83261163/125000000,-332717317/500000000⟩,⟨-279956019/1000000000,-278689437/1000000000⟩⟩⟩
def ordered190 : OrderedRow := ⟨transfer190,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero190 : ZeroOn (36/125) (1441/5000) := by
  apply zeroOfSearch transfer190 ordered190.checked
  s27_certificate

def transfer191 : TransferBox := ⟨⟨1441/5000,721/2500⟩,⟨154221493/250000000,123480239/200000000⟩,⟨⟨113338031/200000000,566911121/1000000000⟩,⟨-665434861/1000000000,-664779869/1000000000⟩,⟨-280166567/1000000000,-139449897/500000000⟩⟩⟩
def ordered191 : OrderedRow := ⟨transfer191,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero191 : ZeroOn (1441/5000) (721/2500) := by
  apply zeroOfSearch transfer191 ordered191.checked
  s27_certificate

def transfer192 : TransferBox := ⟨⟨721/2500,1443/5000⟩,⟨154092563/250000000,616885993/1000000000⟩,⟨⟨14172773/25000000,1772287/3125000⟩,⟨-664780097/1000000000,-332062391/500000000⟩,⟨-280378357/1000000000,-279111393/1000000000⟩⟩⟩
def ordered192 : OrderedRow := ⟨transfer192,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero192 : ZeroOn (721/2500) (1443/5000) := by
  apply zeroOfSearch transfer192 ordered192.checked
  s27_certificate

def transfer193 : TransferBox := ⟨⟨1443/5000,361/1250⟩,⟨153963503/250000000,616370273/1000000000⟩,⟨⟨567131639/1000000000,567352513/1000000000⟩,⟨-66412501/100000000,-663469371/1000000000⟩,⟨-8768481/31250000,-139662117/500000000⟩⟩⟩
def ordered193 : OrderedRow := ⟨transfer193,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero193 : ZeroOn (1443/5000) (361/1250) := by
  apply zeroOfSearch transfer193 ordered193.checked
  s27_certificate

def transfer194 : TransferBox := ⟨⟨361/1250,289/1000⟩,⟨153834313/250000000,615854033/1000000000⟩,⟨⟨70919039/125000000,567573141/1000000000⟩,⟨-663469599/1000000000,-165703409/250000000⟩,⟨-280805669/1000000000,-139769159/500000000⟩⟩⟩
def ordered194 : OrderedRow := ⟨transfer194,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero194 : ZeroOn (361/1250) (289/1000) := by
  apply zeroOfSearch transfer194 ordered194.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
