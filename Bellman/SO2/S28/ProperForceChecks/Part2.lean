import Bellman.SO2.S28.ProperForceCheck

namespace Bellman.SO2.S28

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem cellPart2_0 : ProperRow.properForceCheck ⟨312300, 312700, 548990907830, 552701871458, -585602833408, -581156462534, -317208117578, -311010116111⟩ = true := by decide +kernel
private theorem cellPart2_1 : ProperRow.properForceCheck ⟨312700, 313100, 547859660455, 551564010666, -584238092554, -579803618520, -317880927879, -311695439736⟩ = true := by decide +kernel
private theorem cellPart2_2 : ProperRow.properForceCheck ⟨313100, 313500, 546731769102, 550429559504, -582878666130, -578455980118, -318550558620, -312377472812⟩ = true := by decide +kernel
private theorem cellPart2_3 : ProperRow.properForceCheck ⟨313500, 313900, 545607206740, 549298490134, -581524504021, -577113498885, -319217045744, -313056252957⟩ = true := by decide +kernel
private theorem cellPart2_4 : ProperRow.properForceCheck ⟨313900, 314300, 544485946720, 548170775120, -580175556885, -575776127108, -319880424602, -313731817153⟩ = true := by decide +kernel
private theorem cellPart2_5 : ProperRow.properForceCheck ⟨314300, 314700, 543367962767, 547046387414, -578831776123, -574443817790, -320540729962, -314404201772⟩ = true := by decide +kernel
private theorem cellPart2_6 : ProperRow.properForceCheck ⟨314700, 315100, 542253228974, 545925300356, -577493113879, -573116524637, -321197996023, -315073442576⟩ = true := by decide +kernel
private theorem cellPart2_7 : ProperRow.properForceCheck ⟨315100, 315500, 541141719794, 544807487657, -576159523011, -571794202042, -321852256425, -315739574743⟩ = true := by decide +kernel
private theorem cellPart2_8 : ProperRow.properForceCheck ⟨315500, 315900, 540033410029, 543692923399, -574830957086, -570476805064, -322503544269, -316402632868⟩ = true := by decide +kernel
private theorem cellPart2_9 : ProperRow.properForceCheck ⟨315900, 316300, 538928274828, 542581582022, -573507370356, -569164289425, -323151892120, -317062650989⟩ = true := by decide +kernel

theorem properTailGroup1 : properRows1.all ProperRow.properForceCheck = true := by
  simp only [properRows1,List.all_cons,List.all_nil,cellPart2_0,cellPart2_1,cellPart2_2,cellPart2_3,cellPart2_4,cellPart2_5,cellPart2_6,cellPart2_7,cellPart2_8,cellPart2_9,Bool.and_self]

end Bellman.SO2.S28
