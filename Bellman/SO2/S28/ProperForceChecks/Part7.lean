import Bellman.SO2.S28.ProperForceCheck

namespace Bellman.SO2.S28

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem cellPart7_0 : ProperRow.properForceCheck ⟨337900, 338700, 480272535168, 487009559310, -508662550965, -500965402165, -358077310396, -346947561843⟩ = true := by decide +kernel
private theorem cellPart7_1 : ProperRow.properForceCheck ⟨338700, 339500, 478363373856, 485083307490, -506458431654, -498790069296, -359113043432, -348014007457⟩ = true := by decide +kernel
private theorem cellPart7_2 : ProperRow.properForceCheck ⟨339500, 340300, 476462740630, 483165773679, -504266961352, -496627010955, -360142189748, -349073476024⟩ = true := by decide +kernel
private theorem cellPart7_3 : ProperRow.properForceCheck ⟨340300, 341100, 474570536705, 481256855265, -502087966566, -494476061610, -361164861031, -350126087246⟩ = true := by decide +kernel
private theorem cellPart7_4 : ProperRow.properForceCheck ⟨341100, 341900, 472686665180, 479356451631, -499921277510, -492337059201, -362181166357, -351171957980⟩ = true := by decide +kernel
private theorem cellPart7_5 : ProperRow.properForceCheck ⟨341900, 342700, 470811030979, 477464464099, -497766728000, -490209845033, -363191212280, -352211202323⟩ = true := by decide +kernel
private theorem cellPart7_6 : ProperRow.properForceCheck ⟨342700, 343500, 468943540803, 475580795875, -495624155343, -488094263683, -364195102909, -353243931706⟩ = true := by decide +kernel
private theorem cellPart7_7 : ProperRow.properForceCheck ⟨343500, 344300, 467084103081, 473705351993, -493493400233, -485990162900, -365192939979, -354270254976⟩ = true := by decide +kernel
private theorem cellPart7_8 : ProperRow.properForceCheck ⟨344300, 345100, 465232627918, 471838039265, -491374306654, -483897393514, -366184822936, -355290278478⟩ = true := by decide +kernel
private theorem cellPart7_9 : ProperRow.properForceCheck ⟨345100, 345900, 463389027055, 469978766233, -489266721782, -481815809352, -367170848995, -356304106131⟩ = true := by decide +kernel

theorem properTailGroup6 : properRows6.all ProperRow.properForceCheck = true := by
  simp only [properRows6,List.all_cons,List.all_nil,cellPart7_0,cellPart7_1,cellPart7_2,cellPart7_3,cellPart7_4,cellPart7_5,cellPart7_6,cellPart7_7,cellPart7_8,cellPart7_9,Bool.and_self]

end Bellman.SO2.S28
