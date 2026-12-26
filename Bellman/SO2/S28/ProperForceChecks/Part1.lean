import Bellman.SO2.S28.ProperForceCheck

namespace Bellman.SO2.S28

set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem cell0 : ProperRow.properForceCheck ⟨310300, 310500, 555919252515, 557792530902, -591723751527, -589468443618, -312063934293, -308931192995⟩ = true := by decide +kernel
private theorem cell1 : ProperRow.properForceCheck ⟨310500, 310700, 555343292405, 557214840000, -591027884628, -588775708268, -312411040568, -309281587870⟩ = true := by decide +kernel
private theorem cell2 : ProperRow.properForceCheck ⟨310700, 310900, 554768215719, 556638039848, -590333414736, -588084355029, -312757289789, -309631110523⟩ = true := by decide +kernel
private theorem cell3 : ProperRow.properForceCheck ⟨310900, 311100, 554194018742, 556062126673, -589640335025, -587394377196, -313102686988, -309979766107⟩ = true := by decide +kernel
private theorem cell4 : ProperRow.properForceCheck ⟨311100, 311300, 553620697783, 555487096727, -588948638722, -586705768113, -313447237160, -310327559736⟩ = true := by decide +kernel
private theorem cell5 : ProperRow.properForceCheck ⟨311300, 311500, 553048249181, 554912946293, -588258319110, -586018521179, -313790945255, -310674496472⟩ = true := by decide +kernel
private theorem cell6 : ProperRow.properForceCheck ⟨311500, 311700, 552476669302, 554339671681, -587569369525, -585332629846, -314133816176, -311020581338⟩ = true := by decide +kernel
private theorem cell7 : ProperRow.properForceCheck ⟨311700, 311900, 551905954538, 553767269227, -586881783353, -584648087615, -314475854789, -311365819313⟩ = true := by decide +kernel
private theorem cell8 : ProperRow.properForceCheck ⟨311900, 312100, 551336101307, 553195735296, -586195554036, -583964888040, -314817065918, -311710215332⟩ = true := by decide +kernel
private theorem cell9 : ProperRow.properForceCheck ⟨312100, 312300, 550767106055, 552625066280, -585510675067, -583283024724, -315157454341, -312053774287⟩ = true := by decide +kernel

theorem properTailGroup0 : properRows0.all ProperRow.properForceCheck = true := by
  simp only [properRows0,List.all_cons,List.all_nil,cell0,cell1,cell2,cell3,cell4,cell5,cell6,cell7,cell8,cell9,Bool.and_self]

end Bellman.SO2.S28
