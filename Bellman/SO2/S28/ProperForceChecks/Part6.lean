import Bellman.SO2.S28.ProperForceCheck

namespace Bellman.SO2.S28

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem cellPart6_0 : ProperRow.properForceCheck ⟨329900, 330700, 499856389207, 506775699898, -531440511648, -523432956071, -347331090575, -335870790416⟩ = true := by decide +kernel
private theorem cellPart6_1 : ProperRow.properForceCheck ⟨330700, 331500, 497856057150, 504756138245, -529099453286, -521124927777, -348439473965, -337014291454⟩ = true := by decide +kernel
private theorem cellPart6_2 : ProperRow.properForceCheck ⟨331500, 332300, 495865357934, 502746445200, -526773011306, -518831046045, -349539989411, -338149438341⟩ = true := by decide +kernel
private theorem cellPart6_3 : ProperRow.properForceCheck ⟨332300, 333100, 493884170493, 500746494404, -524460967793, -516551103969, -350632780087, -339276385313⟩ = true := by decide +kernel
private theorem cellPart6_4 : ProperRow.properForceCheck ⟨333100, 333900, 491912376316, 498756162227, -522163109961, -514284899406, -351717985508, -340395282581⟩ = true := by decide +kernel
private theorem cellPart6_5 : ProperRow.properForceCheck ⟨333900, 334700, 489949859362, 496775327679, -519879229982, -512032234820, -352795741659, -341506276477⟩ = true := by decide +kernel
private theorem cellPart6_6 : ProperRow.properForceCheck ⟨334700, 335500, 487996505986, 494803872328, -517609124822, -509792917134, -353866181113, -342609509585⟩ = true := by decide +kernel
private theorem cellPart6_7 : ProperRow.properForceCheck ⟨335500, 336300, 486052204866, 492841680217, -515352596086, -507566757591, -354929433147, -343705120874⟩ = true := by decide +kernel
private theorem cellPart6_8 : ProperRow.properForceCheck ⟨336300, 337100, 484116846929, 490888637789, -513109449869, -505353571612, -355985623856, -344793245821⟩ = true := by decide +kernel
private theorem cellPart6_9 : ProperRow.properForceCheck ⟨337100, 337900, 482190325287, 488944633813, -510879496613, -503153178671, -357034876258, -345874016529⟩ = true := by decide +kernel

theorem properTailGroup5 : properRows5.all ProperRow.properForceCheck = true := by
  simp only [properRows5,List.all_cons,List.all_nil,cellPart6_0,cellPart6_1,cellPart6_2,cellPart6_3,cellPart6_4,cellPart6_5,cellPart6_6,cellPart6_7,cellPart6_8,cellPart6_9,Bool.and_self]

end Bellman.SO2.S28
