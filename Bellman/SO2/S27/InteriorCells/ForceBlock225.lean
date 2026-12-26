import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer225 : TransferBox := ⟨⟨59/200,369/1250⟩,⟨149763757/250000000,599588359/1000000000⟩,⟨⟨71771379/125000000,574390489/1000000000⟩,⟨-642986757/1000000000,-160580079/250000000⟩,⟨-288066253/1000000000,-286792593/1000000000⟩⟩⟩
def ordered225 : OrderedRow := ⟨transfer225,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero225 : ZeroOn (59/200) (369/1250) := by
  apply zeroOfSearch transfer225 ordered225.checked
  s27_certificate

def transfer226 : TransferBox := ⟨⟨369/1250,1477/5000⟩,⟨59852117/100000000,599055049/1000000000⟩,⟨⟨35899393/62500000,287304851/500000000⟩,⟨-642320543/1000000000,-641653749/1000000000⟩,⟨-57664089/200000000,-28704657/100000000⟩⟩⟩
def ordered226 : OrderedRow := ⟨transfer226,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero226 : ZeroOn (369/1250) (1477/5000) := by
  apply zeroOfSearch transfer226 ordered226.checked
  s27_certificate

def transfer227 : TransferBox := ⟨⟨1477/5000,739/2500⟩,⟨149496691/250000000,598521191/1000000000⟩,⟨⟨574609501/1000000000,71853609/125000000⟩,⟨-641653977/1000000000,-640986831/1000000000⟩,⟨-18035993/62500000,-143650899/500000000⟩⟩⟩
def ordered227 : OrderedRow := ⟨transfer227,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero227 : ZeroOn (1477/5000) (739/2500) := by
  apply zeroOfSearch transfer227 ordered227.checked
  s27_certificate

def transfer228 : TransferBox := ⟨⟨739/2500,1479/5000⟩,⟨18670369/31250000,119597357/200000000⟩,⟨⟨574828671/1000000000,287523999/500000000⟩,⟨-320493529/500000000,-640319559/1000000000⟩,⟨-288832583/1000000000,-287558277/1000000000⟩⟩⟩
def ordered228 : OrderedRow := ⟨transfer228,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero228 : ZeroOn (739/2500) (1479/5000) := by
  apply zeroOfSearch transfer228 ordered228.checked
  s27_certificate

def transfer229 : TransferBox := ⟨⟨1479/5000,37/125⟩,⟨596916301/1000000000,597451829/1000000000⟩,⟨⟨575047797/1000000000,287633541/500000000⟩,⟨-320159893/500000000,-639651931/1000000000⟩,⟨-289090531/1000000000,-287816007/1000000000⟩⟩⟩
def ordered229 : OrderedRow := ⟨transfer229,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero229 : ZeroOn (1479/5000) (37/125) := by
  apply zeroOfSearch transfer229 ordered229.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
