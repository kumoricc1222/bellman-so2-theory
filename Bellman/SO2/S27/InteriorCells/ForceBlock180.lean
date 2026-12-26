import Bellman.SO2.S27.BandAssembly
import Bellman.SO2.S27.ProperReplay
import Bellman.SO2.S27.CertificateReplay

namespace Bellman.SO2.S27.InteriorCells
open BandAssembly FiniteGateFirstCell OrderCover
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def transfer180 : TransferBox := ⟨⟨143/500,1431/5000⟩,⟨12450497/20000000,311517211/500000000⟩,⟨⟨564258721/1000000000,8820003/15625000⟩,⟨-672616209/1000000000,-83995589/125000000⟩,⟨-138959427/500000000,-276654149/1000000000⟩⟩⟩
def ordered180 : OrderedRow := ⟨transfer180,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
private def zr180_0 : TransferBox := ⟨⟨143/500,11441/40000⟩,⟨124594147/200000000,311517211/500000000⟩,⟨⟨1410647/2500000,1128573/2000000⟩,⟨-3363081/5000000,-3362673/5000000⟩,⟨-1386397/5000000,-692803/2500000⟩⟩⟩
private theorem z180_0 : ZeroOn (143/500) (11441/40000) :=
  zeroCell zr180_0 12 (by s27_certificate) (by decide) (by s27_certificate)
private def zr180_1 : TransferBox := ⟨⟨11441/40000,5721/20000⟩,⟨622907061/1000000000,155742689/250000000⟩,⟨⟨352679/625000,2821571/5000000⟩,⟨-1681337/2500000,-1681133/2500000⟩,⟨-34663/125000,-1385729/5000000⟩⟩⟩
private theorem z180_1 : ZeroOn (11441/40000) (5721/20000) :=
  zeroCell zr180_1 12 (by s27_certificate) (by decide) (by s27_certificate)
private def zr180_2 : TransferBox := ⟨⟨5721/20000,11443/40000⟩,⟨622843379/1000000000,311453541/500000000⟩,⟨⟨5643141/10000000,5643419/10000000⟩,⟨-3362267/5000000,-3361859/5000000⟩,⟨-2773287/10000000,-554341/2000000⟩⟩⟩
private theorem z180_2 : ZeroOn (5721/20000) (11443/40000) :=
  zeroCell zr180_2 12 (by s27_certificate) (by decide) (by s27_certificate)
private def zr180_3 : TransferBox := ⟨⟨11443/40000,2861/10000⟩,⟨622779689/1000000000,3114217/5000000⟩,⟨⟨5643417/10000000,1128739/2000000⟩,⟨-168093/250000,-840363/1250000⟩,⟨-2773533/10000000,-2771951/10000000⟩⟩⟩
private theorem z180_3 : ZeroOn (11443/40000) (2861/10000) :=
  zeroCell zr180_3 12 (by s27_certificate) (by decide) (by s27_certificate)
private def zr180_4 : TransferBox := ⟨⟨2861/10000,2289/8000⟩,⟨622715991/1000000000,62277971/100000000⟩,⟨⟨2821847/5000000,1410993/2500000⟩,⟨-3361453/5000000,-672209/1000000⟩,⟨-138689/500000,-1386099/5000000⟩⟩⟩
private theorem z180_4 : ZeroOn (2861/10000) (2289/8000) :=
  zeroCell zr180_4 12 (by s27_certificate) (by decide) (by s27_certificate)
private def zr180_5 : TransferBox := ⟨⟨2289/8000,5723/20000⟩,⟨311326143/500000000,155679003/250000000⟩,⟨⟨5643971/10000000,705531/1250000⟩,⟨-1680523/2500000,-1680319/2500000⟩,⟨-2774027/10000000,-554489/2000000⟩⟩⟩
private theorem z180_5 : ZeroOn (2289/8000) (5723/20000) :=
  zeroCell zr180_5 12 (by s27_certificate) (by decide) (by s27_certificate)
private def zr180_6 : TransferBox := ⟨⟨5723/20000,11447/40000⟩,⟨155647143/250000000,622652307/1000000000⟩,⟨⟨5644247/10000000,225781/400000⟩,⟨-6721277/10000000,-3360231/5000000⟩,⟨-1387137/5000000,-693173/2500000⟩⟩⟩
private theorem z180_6 : ZeroOn (5723/20000) (11447/40000) :=
  zeroCell zr180_6 12 (by s27_certificate) (by decide) (by s27_certificate)
private def zr180_7 : TransferBox := ⟨⟨11447/40000,1431/5000⟩,⟨12450497/20000000,622588593/1000000000⟩,⟨⟨1411131/2500000,2822401/5000000⟩,⟨-6720463/10000000,-209989/312500⟩,⟨-1387261/5000000,-138647/500000⟩⟩⟩
private theorem z180_7 : ZeroOn (11447/40000) (1431/5000) :=
  zeroCell zr180_7 12 (by s27_certificate) (by decide) (by s27_certificate)
theorem zero180 : ZeroOn (143/500) (1431/5000) := (zeroJoin (zeroJoin (zeroJoin z180_0 z180_1) (zeroJoin z180_2 z180_3)) (zeroJoin (zeroJoin z180_4 z180_5) (zeroJoin z180_6 z180_7)))

def transfer181 : TransferBox := ⟨⟨1431/5000,179/625⟩,⟨622014789/1000000000,622524871/1000000000⟩,⟨⟨564479991/1000000000,70587677/125000000⟩,⟨-33598247/50000000,-671313129/1000000000⟩,⟨-34764623/125000000,-138426047/500000000⟩⟩⟩
def ordered181 : OrderedRow := ⟨transfer181,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero181 : ZeroOn (1431/5000) (179/625) := by
  apply zeroOfSearch transfer181 ordered181.checked
  s27_certificate

def transfer182 : TransferBox := ⟨⟨179/625,1433/5000⟩,⟨621504217/1000000000,62201481/100000000⟩,⟨⟨112940243/200000000,564922593/1000000000⟩,⟨-671313357/1000000000,-670661231/1000000000⟩,⟨-69579089/250000000,-3463141/12500000⟩⟩⟩
def ordered182 : OrderedRow := ⟨transfer182,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero182 : ZeroOn (179/625) (1433/5000) := by
  apply zeroOfSearch transfer182 ordered182.checked
  s27_certificate

def transfer183 : TransferBox := ⟨⟨1433/5000,717/2500⟩,⟨124198627/200000000,310752119/500000000⟩,⟨⟨70615299/125000000,141285931/250000000⟩,⟨-670661459/1000000000,-670009019/1000000000⟩,⟨-34814621/125000000,-277251707/1000000000⟩⟩⟩
def ordered183 : OrderedRow := ⟨transfer183,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero183 : ZeroOn (1433/5000) (717/2500) := by
  apply zeroOfSearch transfer183 ordered183.checked
  s27_certificate

def transfer184 : TransferBox := ⟨⟨717/2500,287/1000⟩,⟨31024077/50000000,155248289/250000000⟩,⟨⟨565143523/1000000000,565364809/1000000000⟩,⟨-670009247/1000000000,-66935649/100000000⟩,⟨-139359411/500000000,-69363343/250000000⟩⟩⟩
def ordered184 : OrderedRow := ⟨transfer184,by s27_certificate,by s27_certificate,by s27_proper_certificate⟩
theorem zero184 : ZeroOn (717/2500) (287/1000) := by
  apply zeroOfSearch transfer184 ordered184.checked
  s27_certificate

end Bellman.SO2.S27.InteriorCells
