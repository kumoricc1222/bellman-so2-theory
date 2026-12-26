import Bellman.RightPilot.Continue25.MassData0
import Bellman.RightPilot.Continue25.MassData1
import Bellman.RightPilot.Continue25.MassData2
import Bellman.RightPilot.Continue25.MassData3
import Bellman.RightPilot.Continue25.MassData4
import Bellman.RightPilot.Continue25.MassData5
import Bellman.RightPilot.Continue25.MassData6
import Bellman.RightPilot.Continue25.MassData7
import Bellman.RightPilot.Continue25.MassData8
import Bellman.RightPilot.Continue25.MassData9
import Bellman.RightPilot.Continue25.MassData10
open Set Bellman.SO2
open Bellman.RightPilot.Arc25 Bellman.RightPilot.Arc25.Atlas
namespace Bellman.RightPilot.Continue25
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false


theorem mass_strictAntiOn :
    StrictAntiOn (fun z => mass z (Gap.P z) (Gap.r z) (Gap.s z))
      (Icc (21/100:ℝ) (237/1000:ℝ)) := by
  have hm : MonotoneOn (fun z => -(mass z (Gap.P z) (Gap.r z) (Gap.s z)) - z/100) (Icc (21/100:ℝ) (237/1000:ℝ)) := by
    apply MassBand.join (b := (8921/40000:ℝ)) (by norm_num) (by norm_num)
    · apply MassBand.join (b := (8641/40000:ℝ)) (by norm_num) (by norm_num)
      · apply MassBand.join (b := (8501/40000:ℝ)) (by norm_num) (by norm_num)
        · apply MassBand.join (b := (8441/40000:ℝ)) (by norm_num) (by norm_num)
          · apply MassBand.join (b := (8401/40000:ℝ)) (by norm_num) (by norm_num)
            · exact massBand84
            · apply MassBand.join (b := (8421/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand85
              · exact massBand86
          · apply MassBand.join (b := (8461/40000:ℝ)) (by norm_num) (by norm_num)
            · exact massBand87
            · apply MassBand.join (b := (8481/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand88
              · exact massBand89
        · apply MassBand.join (b := (8561/40000:ℝ)) (by norm_num) (by norm_num)
          · apply MassBand.join (b := (8521/40000:ℝ)) (by norm_num) (by norm_num)
            · exact massBand90
            · apply MassBand.join (b := (8541/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand91
              · exact massBand92
          · apply MassBand.join (b := (8601/40000:ℝ)) (by norm_num) (by norm_num)
            · apply MassBand.join (b := (8581/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand93
              · exact massBand94
            · apply MassBand.join (b := (8621/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand95
              · exact massBand96
      · apply MassBand.join (b := (8781/40000:ℝ)) (by norm_num) (by norm_num)
        · apply MassBand.join (b := (8701/40000:ℝ)) (by norm_num) (by norm_num)
          · apply MassBand.join (b := (8661/40000:ℝ)) (by norm_num) (by norm_num)
            · exact massBand97
            · apply MassBand.join (b := (8681/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand98
              · exact massBand99
          · apply MassBand.join (b := (8741/40000:ℝ)) (by norm_num) (by norm_num)
            · apply MassBand.join (b := (8721/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand100
              · exact massBand101
            · apply MassBand.join (b := (8761/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand102
              · exact massBand103
        · apply MassBand.join (b := (8841/40000:ℝ)) (by norm_num) (by norm_num)
          · apply MassBand.join (b := (8801/40000:ℝ)) (by norm_num) (by norm_num)
            · exact massBand104
            · apply MassBand.join (b := (8821/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand105
              · exact massBand106
          · apply MassBand.join (b := (8881/40000:ℝ)) (by norm_num) (by norm_num)
            · apply MassBand.join (b := (8861/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand107
              · exact massBand108
            · apply MassBand.join (b := (8901/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand109
              · exact massBand110
    · apply MassBand.join (b := (9201/40000:ℝ)) (by norm_num) (by norm_num)
      · apply MassBand.join (b := (9061/40000:ℝ)) (by norm_num) (by norm_num)
        · apply MassBand.join (b := (8981/40000:ℝ)) (by norm_num) (by norm_num)
          · apply MassBand.join (b := (8941/40000:ℝ)) (by norm_num) (by norm_num)
            · exact massBand111
            · apply MassBand.join (b := (8961/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand112
              · exact massBand113
          · apply MassBand.join (b := (9021/40000:ℝ)) (by norm_num) (by norm_num)
            · apply MassBand.join (b := (9001/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand114
              · exact massBand115
            · apply MassBand.join (b := (9041/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand116
              · exact massBand117
        · apply MassBand.join (b := (9121/40000:ℝ)) (by norm_num) (by norm_num)
          · apply MassBand.join (b := (9081/40000:ℝ)) (by norm_num) (by norm_num)
            · exact massBand118
            · apply MassBand.join (b := (9101/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand119
              · exact massBand120
          · apply MassBand.join (b := (9161/40000:ℝ)) (by norm_num) (by norm_num)
            · apply MassBand.join (b := (9141/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand121
              · exact massBand122
            · apply MassBand.join (b := (9181/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand123
              · exact massBand124
      · apply MassBand.join (b := (9341/40000:ℝ)) (by norm_num) (by norm_num)
        · apply MassBand.join (b := (9261/40000:ℝ)) (by norm_num) (by norm_num)
          · apply MassBand.join (b := (9221/40000:ℝ)) (by norm_num) (by norm_num)
            · exact massBand125
            · apply MassBand.join (b := (9241/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand126
              · exact massBand127
          · apply MassBand.join (b := (9301/40000:ℝ)) (by norm_num) (by norm_num)
            · apply MassBand.join (b := (9281/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand128
              · exact massBand129
            · apply MassBand.join (b := (9321/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand130
              · exact massBand131
        · apply MassBand.join (b := (9401/40000:ℝ)) (by norm_num) (by norm_num)
          · apply MassBand.join (b := (9361/40000:ℝ)) (by norm_num) (by norm_num)
            · exact massBand132
            · apply MassBand.join (b := (9381/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand133
              · exact massBand134
          · apply MassBand.join (b := (9441/40000:ℝ)) (by norm_num) (by norm_num)
            · apply MassBand.join (b := (9421/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand135
              · exact massBand136
            · apply MassBand.join (b := (9461/40000:ℝ)) (by norm_num) (by norm_num)
              · exact massBand137
              · exact massBand138
  intro z hz w hw h
  have he := hm hz hw h.le
  dsimp at he
  linarith only [he,h]

end Bellman.RightPilot.Continue25
