import Bellman.SO2.S28.ProperForceCheck

namespace Bellman.SO2.S28

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem cellPart9_0 : ProperRow.properForceCheck ⟨353900, 354700, 443605387317, 450032819142, -466802089775, -459617559022, -377656348472, -367074791239⟩ = true := by decide +kernel
private theorem cellPart9_1 : ProperRow.properForceCheck ⟨354700, 355500, 441849931867, 448263456964, -464821734717, -457659778472, -378578950078, -368021586725⟩ = true := by decide +kernel
private theorem cellPart9_2 : ProperRow.properForceCheck ⟨355500, 356300, 440101333680, 446501083093, -462851154417, -455711520534, -379496783775, -368963347364⟩ = true := by decide +kernel
private theorem cellPart9_3 : ProperRow.properForceCheck ⟨356300, 357100, 438359523332, 444745625924, -460890232421, -453772673275, -380409921715, -369900149880⟩ = true := by decide +kernel
private theorem cellPart9_4 : ProperRow.properForceCheck ⟨357100, 357900, 436624432502, 442997015016, -458938854389, -451843126750, -381318434622, -370832069442⟩ = true := by decide +kernel
private theorem cellPart9_5 : ProperRow.properForceCheck ⟨357900, 358700, 434895993949, 441255181060, -456996908028, -449922772956, -382222391825, -371759179717⟩ = true := by decide +kernel
private theorem cellPart9_6 : ProperRow.properForceCheck ⟨358700, 359500, 433174141487, 439520055852, -455064283049, -448011505782, -383121861297, -372681552908⟩ = true := by decide +kernel
private theorem cellPart9_7 : ProperRow.properForceCheck ⟨359500, 360300, 431458809961, 437791572268, -453140871111, -446109220965, -384016909691, -373599259792⟩ = true := by decide +kernel
private theorem cellPart9_8 : ProperRow.properForceCheck ⟨360300, 361100, 429749935217, 436069664239, -451226565780, -444215816040, -384907602377, -374512369760⟩ = true := by decide +kernel
private theorem cellPart9_9 : ProperRow.properForceCheck ⟨361100, 361900, 428047454086, 434354266722, -449321262470, -442331190298, -385794003477, -375420950856⟩ = true := by decide +kernel

theorem properTailGroup8 : properRows8.all ProperRow.properForceCheck = true := by
  simp only [properRows8,List.all_cons,List.all_nil,cellPart9_0,cellPart9_1,cellPart9_2,cellPart9_3,cellPart9_4,cellPart9_5,cellPart9_6,cellPart9_7,cellPart9_8,cellPart9_9,Bool.and_self]

end Bellman.SO2.S28
