import Bellman.SO2.S28.ProperForceCheck

namespace Bellman.SO2.S28

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem cellPart3_0 : ProperRow.properForceCheck ⟨316300, 316700, 537826289678, 541473438321, -572188717753, -567856611492, -323797332021, -317719662587⟩ = true := by decide +kernel
private theorem cellPart3_1 : ProperRow.properForceCheck ⟨316700, 317100, 536727430396, 540368467433, -570874954863, -566553728259, -324439895510, -318373700609⟩ = true := by decide +kernel
private theorem cellPart3_2 : ProperRow.properForceCheck ⟨317100, 317500, 535631673123, 539266644836, -569566037925, -565255597341, -325079613625, -319024797470⟩ = true := by decide +kernel
private theorem cellPart3_3 : ProperRow.properForceCheck ⟨317500, 317900, 534538994319, 538167946339, -568261923810, -563962176958, -325716516913, -319672985073⟩ = true := by decide +kernel
private theorem cellPart3_4 : ProperRow.properForceCheck ⟨317900, 318300, 533449370754, 537072348076, -566962570009, -562673425921, -326350635451, -320318294813⟩ = true := by decide +kernel
private theorem cellPart3_5 : ProperRow.properForceCheck ⟨318300, 318700, 532362779505, 535979826498, -565667934620, -561389303626, -326981998841, -320960757594⟩ = true := by decide +kernel
private theorem cellPart3_6 : ProperRow.properForceCheck ⟨318700, 319100, 531279197947, 534890358371, -564377976341, -560109770035, -327610636234, -321600403835⟩ = true := by decide +kernel
private theorem cellPart3_7 : ProperRow.properForceCheck ⟨319100, 319500, 530198603751, 533803920764, -563092654450, -558834785673, -328236576328, -322237263482⟩ = true := by decide +kernel
private theorem cellPart3_8 : ProperRow.properForceCheck ⟨319500, 319900, 529120974873, 532720491048, -561811928798, -557564311606, -328859847387, -322871366018⟩ = true := by decide +kernel
private theorem cellPart3_9 : ProperRow.properForceCheck ⟨319900, 320300, 528046289554, 531640046887, -560535759797, -556298309443, -329480477244, -323502740474⟩ = true := by decide +kernel

theorem properTailGroup2 : properRows2.all ProperRow.properForceCheck = true := by
  simp only [properRows2,List.all_cons,List.all_nil,cellPart3_0,cellPart3_1,cellPart3_2,cellPart3_3,cellPart3_4,cellPart3_5,cellPart3_6,cellPart3_7,cellPart3_8,cellPart3_9,Bool.and_self]

end Bellman.SO2.S28
