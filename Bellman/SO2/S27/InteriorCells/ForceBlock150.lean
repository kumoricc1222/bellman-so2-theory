import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer150 : TransferBox := ⟨⟨7/25,1401/5000⟩,⟨637593233/1000000000,319043939/500000000⟩,⟨⟨278799363/500000000,557821621/1000000000⟩,⟨-69201241/100000000,-691369953/1000000000⟩,⟨-34068877/125000000,-271291613/1000000000⟩⟩⟩
def ordered150 : OrderedRow := ⟨transfer150,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer151 : TransferBox := ⟨⟨1401/5000,701/2500⟩,⟨318549061/500000000,318796627/500000000⟩,⟨⟨27891071/50000000,111608853/200000000⟩,⟨-345685091/500000000,-345363717/500000000⟩,⟨-68178001/250000000,-271452431/1000000000⟩⟩⟩
def ordered151 : OrderedRow := ⟨transfer151,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer152 : TransferBox := ⟨⟨701/2500,1403/5000⟩,⟨159150631/250000000,637098143/1000000000⟩,⟨⟨17438877/31250000,279133431/500000000⟩,⟨-690727663/1000000000,-5520677/8000000⟩,⟨-272874227/1000000000,-67903621/250000000⟩⟩⟩
def ordered152 : OrderedRow := ⟨transfer152,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer153 : TransferBox := ⟨⟨1403/5000,351/1250⟩,⟨318053219/500000000,127320509/200000000⟩,⟨⟨558266661/1000000000,55848941/100000000⟩,⟨-690084853/1000000000,-172360381/250000000⟩,⟨-136518843/500000000,-271777773/1000000000⟩⟩⟩
def ordered153 : OrderedRow := ⟨transfer153,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer154 : TransferBox := ⟨⟨351/1250,281/1000⟩,⟨317804931/500000000,636106459/1000000000⟩,⟨⟨558489209/1000000000,55871191/100000000⟩,⟨-86180219/125000000,-688798129/1000000000⟩,⟨-273202383/1000000000,-271942297/1000000000⟩⟩⟩
def ordered154 : OrderedRow := ⟨transfer154,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
