import Bellman.SO2.S28.ProperForceCheck

namespace Bellman.SO2.S28

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem cellPart4_0 : ProperRow.properForceCheck ⟨320300, 320700, 526974526311, 530562566235, -559264108410, -555036741316, -330098493311, -324131415434⟩ = true := by decide +kernel
private theorem cellPart4_1 : ProperRow.properForceCheck ⟨320700, 321100, 525905663933, 529488027327, -557996936136, -553779569872, -330713922588, -324757419051⟩ = true := by decide +kernel
private theorem cellPart4_2 : ProperRow.properForceCheck ⟨321100, 321500, 524839681475, 528416408677, -556734205005, -552526758266, -331326791675, -325380779051⟩ = true := by decide +kernel
private theorem cellPart4_3 : ProperRow.properForceCheck ⟨321500, 321900, 523776558255, 527347689072, -555475877566, -551278270148, -331937126772, -326001522739⟩ = true := by decide +kernel
private theorem cellPart4_4 : ProperRow.properForceCheck ⟨321900, 322300, 522716273847, 526281847563, -554221916870, -550034069655, -332544953696, -326619677019⟩ = true := by decide +kernel
private theorem cellPart4_5 : ProperRow.properForceCheck ⟨322300, 322700, 521658808077, 525218863467, -552972286474, -548794121403, -333150297883, -327235268389⟩ = true := by decide +kernel
private theorem cellPart4_6 : ProperRow.properForceCheck ⟨322700, 323100, 520604141021, 524158716356, -551726950418, -547558390476, -333753184393, -327848322957⟩ = true := by decide +kernel
private theorem cellPart4_7 : ProperRow.properForceCheck ⟨323100, 323500, 519552252994, 523101386055, -550485873226, -546326842415, -334353637928, -328458866446⟩ = true := by decide +kernel
private theorem cellPart4_8 : ProperRow.properForceCheck ⟨323500, 323900, 518503124552, 522046852636, -549249019887, -545099443216, -334951682830, -329066924206⟩ = true := by decide +kernel
private theorem cellPart4_9 : ProperRow.properForceCheck ⟨323900, 324300, 517456736484, 520995096417, -548016355858, -543876159315, -335547343092, -329672521213⟩ = true := by decide +kernel

theorem properTailGroup3 : properRows3.all ProperRow.properForceCheck = true := by
  simp only [properRows3,List.all_cons,List.all_nil,cellPart4_0,cellPart4_1,cellPart4_2,cellPart4_3,cellPart4_4,cellPart4_5,cellPart4_6,cellPart4_7,cellPart4_8,cellPart4_9,Bool.and_self]

end Bellman.SO2.S28
