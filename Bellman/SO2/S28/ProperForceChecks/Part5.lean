import Bellman.SO2.S28.ProperForceCheck

namespace Bellman.SO2.S28

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem cellPart5_0 : ProperRow.properForceCheck ⟨324300, 324700, 516413069812, 519946097952, -546787847045, -542656957587, -336140642359, -330275682083⟩ = true := by decide +kernel
private theorem cellPart5_1 : ProperRow.properForceCheck ⟨324700, 325100, 515372105779, 518899838030, -545563459797, -541441805326, -336731603945, -330876431080⟩ = true := by decide +kernel
private theorem cellPart5_2 : ProperRow.properForceCheck ⟨325100, 325500, 514333825855, 517856297673, -544343160904, -540230670253, -337320250830, -331474792115⟩ = true := by decide +kernel
private theorem cellPart5_3 : ProperRow.properForceCheck ⟨325500, 325900, 513298211725, 516815458127, -543126917583, -539023520497, -337906605671, -332070788763⟩ = true := by decide +kernel
private theorem cellPart5_4 : ProperRow.properForceCheck ⟨325900, 326300, 512265245288, 515777300859, -541914697468, -537820324589, -338490690809, -332664444264⟩ = true := by decide +kernel
private theorem cellPart5_5 : ProperRow.properForceCheck ⟨326300, 326700, 511234908654, 514741807557, -540706468609, -536621051457, -339072528273, -333255781528⟩ = true := by decide +kernel
private theorem cellPart5_6 : ProperRow.properForceCheck ⟨326700, 327500, 507956561255, 514955260528, -540955456902, -532810848913, -342815878459, -331210010616⟩ = true := by decide +kernel
private theorem cellPart5_7 : ProperRow.properForceCheck ⟨327500, 328300, 505916433135, 512894902982, -538553644896, -530444064260, -343957243301, -332388556477⟩ = true := by decide +kernel
private theorem cellPart5_8 : ProperRow.properForceCheck ⟨328300, 329100, 503886449367, 510844948663, -536167375897, -528092304755, -345090128176, -333558087912⟩ = true := by decide +kernel
private theorem cellPart5_9 : ProperRow.properForceCheck ⟨329100, 329900, 501866477805, 508805259339, -533796409614, -525755342757, -346214692276, -334718776814⟩ = true := by decide +kernel

theorem properTailGroup4 : properRows4.all ProperRow.properForceCheck = true := by
  simp only [properRows4,List.all_cons,List.all_nil,cellPart5_0,cellPart5_1,cellPart5_2,cellPart5_3,cellPart5_4,cellPart5_5,cellPart5_6,cellPart5_7,cellPart5_8,cellPart5_9,Bool.and_self]

end Bellman.SO2.S28
