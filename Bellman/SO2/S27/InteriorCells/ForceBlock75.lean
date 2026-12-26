import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer75 : TransferBox := ⟨⟨53/200,663/2500⟩,⟨673385661/1000000000,336922807/500000000⟩,⟨⟨270376337/500000000,270489717/500000000⟩,⟨-29576053/40000000,-369389397/500000000⟩,⟨-32999397/125000000,-131373797/500000000⟩⟩⟩
def ordered75 : OrderedRow := ⟨transfer75,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer76 : TransferBox := ⟨⟨663/2500,1327/5000⟩,⟨672925287/1000000000,336692841/500000000⟩,⟨⟨540979233/1000000000,270602969/500000000⟩,⟨-738779023/1000000000,-738156247/1000000000⟩,⟨-264063573/1000000000,-262815841/1000000000⟩⟩⟩
def ordered76 : OrderedRow := ⟨transfer76,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer77 : TransferBox := ⟨⟨1327/5000,166/625⟩,⟨67246447/100000000,168231327/250000000⟩,⟨⟨541205737/1000000000,135358097/250000000⟩,⟨-184539119/250000000,-368766727/500000000⟩,⟨-264133207/1000000000,-262885323/1000000000⟩⟩⟩
def ordered77 : OrderedRow := ⟨transfer77,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer78 : TransferBox := ⟨⟨166/625,1329/5000⟩,⟨67200321/100000000,672464491/1000000000⟩,⟨⟨541432187/1000000000,541658783/1000000000⟩,⟨-737533683/1000000000,-147382083/200000000⟩,⟨-264204077/1000000000,-262956043/1000000000⟩⟩⟩
def ordered78 : OrderedRow := ⟨transfer78,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

def transfer79 : TransferBox := ⟨⟨1329/5000,133/500⟩,⟨335770753/500000000,672003231/1000000000⟩,⟨⟨270829291/500000000,135471281/250000000⟩,⟨-184227661/250000000,-736287129/1000000000⟩,⟨-33034523/125000000,-263027997/1000000000⟩⟩⟩
def ordered79 : OrderedRow := ⟨transfer79,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩

end Bellman.SO2.S27.InteriorCells
