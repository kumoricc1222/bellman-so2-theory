import Bellman.SO2.S28.ProperForceCheck

namespace Bellman.SO2.S28

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem cellPart8_0 : ProperRow.properForceCheck ⟨345900, 346700, 461553213819, 468127443117, -487170495894, -479745267149, -368151113216, -357311839505⟩ = true := by decide +kernel
private theorem cellPart8_1 : ProperRow.properForceCheck ⟨346700, 347500, 459725103083, 466283981770, -485085482276, -477685626465, -369125708566, -358313577897⟩ = true := by decide +kernel
private theorem cellPart8_2 : ProperRow.properForceCheck ⟨347500, 348300, 457904611224, 464448295635, -483011537140, -475636749611, -370094725985, -359309418397⟩ = true := by decide +kernel
private theorem cellPart8_3 : ProperRow.properForceCheck ⟨348300, 349100, 456091656085, 462620299702, -480948519543, -473598501570, -371058254439, -360299455950⟩ = true := by decide +kernel
private theorem cellPart8_4 : ProperRow.properForceCheck ⟨349100, 349900, 454286156933, 460799910464, -478896291304, -471570749923, -372016380987, -361283783431⟩ = true := by decide +kernel
private theorem cellPart8_5 : ProperRow.properForceCheck ⟨349900, 350700, 452488034424, 458987045881, -476854716930, -469553364779, -372969190835, -362262491698⟩ = true := by decide +kernel
private theorem cellPart8_6 : ProperRow.properForceCheck ⟨350700, 351500, 450697210569, 457181625338, -474823663542, -467546218709, -373916767381, -363235669654⟩ = true := by decide +kernel
private theorem cellPart8_7 : ProperRow.properForceCheck ⟨351500, 352300, 448913608694, 455383569610, -472803000802, -465549186675, -374859192285, -364203404308⟩ = true := by decide +kernel
private theorem cellPart8_8 : ProperRow.properForceCheck ⟨352300, 353100, 447137153413, 453592800823, -470792600842, -463562145972, -375796545498, -365165780828⟩ = true := by decide +kernel
private theorem cellPart8_9 : ProperRow.properForceCheck ⟨353100, 353900, 445367770592, 451809242423, -468792338205, -461584976164, -376728905326, -366122882592⟩ = true := by decide +kernel

theorem properTailGroup7 : properRows7.all ProperRow.properForceCheck = true := by
  simp only [properRows7,List.all_cons,List.all_nil,cellPart8_0,cellPart8_1,cellPart8_2,cellPart8_3,cellPart8_4,cellPart8_5,cellPart8_6,cellPart8_7,cellPart8_8,cellPart8_9,Bool.and_self]

end Bellman.SO2.S28
