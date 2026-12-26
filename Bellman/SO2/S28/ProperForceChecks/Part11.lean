import Bellman.SO2.S28.ProperForceCheck

namespace Bellman.SO2.S28

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem cellPart11_0 : ProperRow.properForceCheck ⟨369900, 370700, 409724991772, 415896947073, -428928874493, -422152566774, -395278351768, -385134650301⟩ = true := by decide +kernel
private theorem cellPart11_1 : ProperRow.properForceCheck ⟨370700, 371500, 408094635229, 414254946166, -427124054582, -420366020738, -396117842162, -385993747279⟩ = true := by decide +kernel
private theorem cellPart11_2 : ProperRow.properForceCheck ⟨371500, 372300, 406469931018, 412618693824, -425327026861, -418587086749, -396953774432, -386849092140⟩ = true := by decide +kernel
private theorem cellPart11_3 : ProperRow.properForceCheck ⟨372300, 373100, 404850827623, 410988137181, -423537708493, -416815684750, -397786198222, -387700737350⟩ = true := by decide +kernel
private theorem cellPart11_4 : ProperRow.properForceCheck ⟨373100, 373900, 403237274231, 409363224104, -421756017936, -415051735917, -398615162325, -388548734463⟩ = true := by decide +kernel
private theorem cellPart11_5 : ProperRow.properForceCheck ⟨373900, 374700, 401629220718, 407743903180, -419981874921, -413295162635, -399440714704, -389393134140⟩ = true := by decide +kernel
private theorem cellPart11_6 : ProperRow.properForceCheck ⟨374700, 375500, 400026617639, 406130123700, -418215200418, -411545888473, -400262902506, -390233986169⟩ = true := by decide +kernel
private theorem cellPart11_7 : ProperRow.properForceCheck ⟨375500, 376300, 398429416208, 404521835645, -416455916612, -409803838156, -401081772091, -391071339490⟩ = true := by decide +kernel
private theorem cellPart11_8 : ProperRow.properForceCheck ⟨376300, 377100, 396837568288, 402918989667, -414703946871, -408068937539, -401897369045, -391905242218⟩ = true := by decide +kernel
private theorem cellPart11_9 : ProperRow.properForceCheck ⟨377100, 377900, 395251026380, 401321537083, -412959215729, -406341113588, -402709738194, -392735741653⟩ = true := by decide +kernel

theorem properTailGroup10 : properRows10.all ProperRow.properForceCheck = true := by
  simp only [properRows10,List.all_cons,List.all_nil,cellPart11_0,cellPart11_1,cellPart11_2,cellPart11_3,cellPart11_4,cellPart11_5,cellPart11_6,cellPart11_7,cellPart11_8,cellPart11_9,Bool.and_self]

end Bellman.SO2.S28
