import Bellman.SO2.S28.ProperForceCheck

namespace Bellman.SO2.S28

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem cellPart10_0 : ProperRow.properForceCheck ⟨361900, 362700, 426351304358, 432645315683, -447424858409, -440455244745, -386676175890, -376325069807⟩ = true := by decide +kernel
private theorem cellPart10_1 : ProperRow.properForceCheck ⟨362700, 363500, 424661424759, 430942748064, -445537252585, -438587882058, -387554181338, -377224792070⟩ = true := by decide +kernel
private theorem cellPart10_2 : ProperRow.properForceCheck ⟨363500, 364300, 422977754932, 429246501770, -443658345710, -436729006545, -388428080382, -378120181851⟩ = true := by decide +kernel
private theorem cellPart10_3 : ProperRow.properForceCheck ⟨364300, 365100, 421300235416, 427556515641, -441788040176, -434878524111, -389297932462, -379011302149⟩ = true := by decide +kernel
private theorem cellPart10_4 : ProperRow.properForceCheck ⟨365100, 365900, 419628807624, 425872729432, -439926240012, -433036342212, -390163795922, -379898214782⟩ = true := by decide +kernel
private theorem cellPart10_5 : ProperRow.properForceCheck ⟨365900, 366700, 417963413826, 424195083793, -438072850848, -431202369826, -391025728038, -380780980420⟩ = true := by decide +kernel
private theorem cellPart10_6 : ProperRow.properForceCheck ⟨366700, 367500, 416303997129, 422523520250, -436227779881, -429376517415, -391883785047, -381659658611⟩ = true := by decide +kernel
private theorem cellPart10_7 : ProperRow.properForceCheck ⟨367500, 368300, 414650501457, 420857981183, -434390935828, -427558696888, -392738022172, -382534307813⟩ = true := by decide +kernel
private theorem cellPart10_8 : ProperRow.properForceCheck ⟨368300, 369100, 413002871539, 419198409807, -432562228897, -425748821573, -393588493644, -383404985426⟩ = true := by decide +kernel
private theorem cellPart10_9 : ProperRow.properForceCheck ⟨369100, 369900, 411361052885, 417544750159, -430741570757, -423946806181, -394435252733, -384271747805⟩ = true := by decide +kernel

theorem properTailGroup9 : properRows9.all ProperRow.properForceCheck = true := by
  simp only [properRows9,List.all_cons,List.all_nil,cellPart10_0,cellPart10_1,cellPart10_2,cellPart10_3,cellPart10_4,cellPart10_5,cellPart10_6,cellPart10_7,cellPart10_8,cellPart10_9,Bool.and_self]

end Bellman.SO2.S28
