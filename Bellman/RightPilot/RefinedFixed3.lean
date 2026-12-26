import Bellman.RightPilot.RefinedReplay

open Bellman.SO2
namespace Bellman.RightPilot.Refined.Fixed

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

private def r11_0 : Window := ⟨119/500, 5951/25000, 87290320196457/100000000000000, 87292611371181/100000000000000, 48785243670601/100000000000000, 48789343098673/100000000000000⟩
private def w11_0 : S27.Gate := ⟨#[2716557299/2000000000, 0, 0, 1529371831/2500000000, 0, 0, 1006825041/10000000000, 0, 0, 258875549/10000000000], 477168359/500000000, masks 11⟩
private theorem checked11_0 : w11_0.check r11_0.box r11_0.limit = true := by verify_refined_gate
private theorem row11_0 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((119/500 : ℚ) : ℝ) ≤ z) (b : z ≤ ((5951/25000 : ℚ) : ℝ)) : Pass 11 z :=
  pass (r := r11_0) (w := w11_0) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked11_0

private def r11_1 : Window := ⟨5951/25000, 23807/100000, 87288601775947/100000000000000, 43645160098229/50000000000000, 3049333943667/6250000000000, 24396208721849/50000000000000⟩
private def w11_1 : S27.Gate := ⟨#[2716741489/2000000000, 0, 0, 6116614069/10000000000, 0, 0, 125652543/1250000000, 0, 0, 259745199/10000000000], 1192907099/1250000000, masks 11⟩
private theorem checked11_1 : w11_1.check r11_1.box r11_1.limit = true := by verify_refined_gate
private theorem row11_1 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((5951/25000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((23807/100000 : ℚ) : ℝ)) : Pass 11 z :=
  pass (r := r11_1) (w := w11_1) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked11_1

private def r11_2 : Window := ⟨23807/100000, 23813/100000, 17457032966687/20000000000000, 21822150443987/25000000000000, 48792417443697/100000000000000, 48798565552689/100000000000000⟩
private def w11_2 : S27.Gate := ⟨#[13584739759/10000000000, 0, 0, 3057895387/5000000000, 0, 0, 1003624163/10000000000, 0, 0, 52123367/2000000000], 2385806157/2500000000, masks 11⟩
private theorem checked11_2 : w11_2.check r11_2.box r11_2.limit = true := by verify_refined_gate
private theorem row11_2 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((23807/100000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((23813/100000 : ℚ) : ℝ)) : Pass 11 z :=
  pass (r := r11_2) (w := w11_2) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked11_2

private def r11_3 : Window := ⟨23813/100000, 23819/100000, 1363776996181/1562500000000, 21821291208359/25000000000000, 3049910347043/6250000000000, 2440235644359/5000000000000⟩
private def w11_3 : S27.Gate := ⟨#[3396530311/2500000000, 0, 0, 764310039/1250000000, 0, 0, 250304519/2500000000, 0, 0, 52384163/2000000000], 9543059051/10000000000, masks 11⟩
private theorem checked11_3 : w11_3.check r11_3.box r11_3.limit = true := by verify_refined_gate
private theorem row11_3 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((23813/100000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((23819/100000 : ℚ) : ℝ)) : Pass 11 z :=
  pass (r := r11_3) (w := w11_3) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked11_3

private def r11_4 : Window := ⟨23819/100000, 953/4000, 87278290542379/100000000000000, 17456345551117/20000000000000, 48804712887179/100000000000000, 6101357430933/12500000000000⟩
private def w11_4 : S27.Gate := ⟨#[3396875689/2500000000, 0, 0, 1528292367/2500000000, 0, 0, 499406321/5000000000, 0, 0, 131612229/5000000000], 9542893473/10000000000, masks 11⟩
private theorem checked11_4 : w11_4.check r11_4.box r11_4.limit = true := by verify_refined_gate
private theorem row11_4 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((23819/100000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((953/4000 : ℚ) : ℝ)) : Pass 11 z :=
  pass (r := r11_4) (w := w11_4) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked11_4

private def r11_5 : Window := ⟨953/4000, 11919/50000, 21817710695671/25000000000000, 4363914527119/5000000000000, 48810859447463/100000000000000, 24412087170089/50000000000000⟩
private def w11_5 : S27.Gate := ⟨#[13592301377/10000000000, 0, 0, 6110173003/10000000000, 0, 0, 496241359/5000000000, 0, 0, 266721063/10000000000], 11929043/12500000, masks 11⟩
private theorem checked11_5 : w11_5.check r11_5.box r11_5.limit = true := by verify_refined_gate
private theorem row11_5 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((953/4000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((11919/50000 : ℚ) : ℝ)) : Pass 11 z :=
  pass (r := r11_5) (w := w11_5) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked11_5

private def r11_6 : Window := ⟨11919/50000, 477/2000, 21815991840849/25000000000000, 17454168556537/20000000000000, 48824174340177/100000000000000, 488364617883/1000000000000⟩
private def w11_6 : S27.Gate := ⟨#[13592902927/10000000000, 0, 0, 1527127513/2500000000, 0, 0, 495011329/5000000000, 0, 0, 53601639/2000000000], 954252111/1000000000, masks 11⟩
private theorem checked11_6 : w11_6.check r11_6.box r11_6.limit = true := by verify_refined_gate
private theorem row11_6 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((11919/50000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((477/2000 : ℚ) : ℝ)) : Pass 11 z :=
  pass (r := r11_6) (w := w11_6) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked11_6

private def r11_7 : Window := ⟨477/2000, 23863/100000, 1745130367623/2000000000000, 87263967363397/100000000000000, 48836461788299/100000000000000, 48849769702631/100000000000000⟩
private def w11_7 : S27.Gate := ⟨#[679800407/500000000, 0, 0, 3052857793/5000000000, 0, 0, 984826267/10000000000, 0, 0, 270831213/10000000000], 190844813/200000000, masks 11⟩
private theorem checked11_7 : w11_7.check r11_7.box r11_7.limit = true := by verify_refined_gate
private theorem row11_7 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((477/2000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((23863/100000 : ℚ) : ℝ)) : Pass 11 z :=
  pass (r := r11_7) (w := w11_7) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked11_7

private def r11_8 : Window := ⟨23863/100000, 191/800, 3489985673323/4000000000000, 87256518381151/100000000000000, 4884976970263/10000000000000, 48862050714231/100000000000000⟩
private def w11_8 : S27.Gate := ⟨#[6799330069/5000000000, 0, 0, 3051519093/5000000000, 0, 0, 980016789/10000000000, 0, 0, 273431399/10000000000], 596364453/625000000, masks 11⟩
private theorem checked11_8 : w11_8.check r11_8.box r11_8.limit = true := by verify_refined_gate
private theorem row11_8 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((23863/100000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((191/800 : ℚ) : ℝ)) : Pass 11 z :=
  pass (r := r11_8) (w := w11_8) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked11_8

private def r11_9 : Window := ⟨191/800, 239/1000, 87235313950257/100000000000000, 21812410458269/25000000000000, 4886205071423/10000000000000, 24443813123161/50000000000000⟩
private def w11_9 : S27.Gate := ⟨#[425247537/312500000, 0, 0, 1219438897/2000000000, 0, 0, 120972021/1250000000, 0, 0, 280191711/10000000000], 2385615877/2500000000, masks 11⟩
private theorem checked11_9 : w11_9.check r11_9.box r11_9.limit = true := by verify_refined_gate
private theorem row11_9 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((191/800 : ℚ) : ℝ) ≤ z) (b : z ≤ ((239/1000 : ℚ) : ℝ)) : Pass 11 z :=
  pass (r := r11_9) (w := w11_9) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked11_9

private def r11_10 : Window := ⟨239/1000, 957/4000, 87220983713783/100000000000000, 43617656975129/50000000000000, 48887626246321/100000000000000, 48913188405583/100000000000000⟩
private def w11_10 : S27.Gate := ⟨#[6804787887/5000000000, 0, 0, 6093741801/10000000000, 0, 0, 240622339/2500000000, 0, 0, 70744563/2500000000], 38164661/40000000, masks 11⟩
private theorem checked11_10 : w11_10.check r11_10.box r11_10.limit = true := by verify_refined_gate
private theorem row11_10 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((239/1000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((957/4000 : ℚ) : ℝ)) : Pass 11 z :=
  pass (r := r11_10) (w := w11_10) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked11_10

private def r11_11 : Window := ⟨957/4000, 479/2000, 87206651122491/100000000000000, 10902622964223/12500000000000, 24456594202791/50000000000000, 48938737212969/100000000000000⟩
private def w11_11 : S27.Gate := ⟨#[3403833667/2500000000, 0, 0, 6088251557/10000000000, 0, 0, 190502863/2000000000, 0, 0, 288385571/10000000000], 2385118871/2500000000, masks 11⟩
private theorem checked11_11 : w11_11.check r11_11.box r11_11.limit = true := by verify_refined_gate
private theorem row11_11 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((957/4000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((479/2000 : ℚ) : ℝ)) : Pass 11 z :=
  pass (r := r11_11) (w := w11_11) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked11_11

private def r11_12 : Window := ⟨479/2000, 959/4000, 43596158087611/50000000000000, 21801662780623/25000000000000, 6117342151621/12500000000000, 48964272689381/100000000000000⟩
private def w11_12 : S27.Gate := ⟨#[3405273477/2500000000, 0, 0, 24331019/40000000, 0, 0, 942550671/10000000000, 0, 0, 146893503/5000000000], 9539785687/10000000000, masks 11⟩
private theorem checked11_12 : w11_12.check r11_12.box r11_12.limit = true := by verify_refined_gate
private theorem row11_12 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((479/2000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((959/4000 : ℚ) : ℝ)) : Pass 11 z :=
  pass (r := r11_12) (w := w11_12) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked11_12

private def r11_13 : Window := ⟨959/4000, 6/25, 87177978870813/100000000000000, 87192316175223/100000000000000, 2448213634469/5000000000000, 3061862178479/6250000000000⟩
private def w11_13 : S27.Gate := ⟨#[1362685347/1000000000, 0, 0, 1519312849/2500000000, 0, 0, 932598437/10000000000, 0, 0, 74795637/2500000000], 4769547927/5000000000, masks 11⟩
private theorem checked11_13 : w11_13.check r11_13.box r11_13.limit = true := by verify_refined_gate
private theorem row11_13 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((959/4000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((6/25 : ℚ) : ℝ)) : Pass 11 z :=
  pass (r := r11_13) (w := w11_13) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked11_13

theorem group11 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25) : Pass 11 z := by
  have a0 : ((119/500 : ℚ) : ℝ) ≤ z := by norm_num; exact lo
  by_cases b0 : z ≤ ((5951/25000 : ℚ) : ℝ)
  · exact row11_0 lo hi a0 b0
  have a1 := (lt_of_not_ge b0).le
  by_cases b1 : z ≤ ((23807/100000 : ℚ) : ℝ)
  · exact row11_1 lo hi a1 b1
  have a2 := (lt_of_not_ge b1).le
  by_cases b2 : z ≤ ((23813/100000 : ℚ) : ℝ)
  · exact row11_2 lo hi a2 b2
  have a3 := (lt_of_not_ge b2).le
  by_cases b3 : z ≤ ((23819/100000 : ℚ) : ℝ)
  · exact row11_3 lo hi a3 b3
  have a4 := (lt_of_not_ge b3).le
  by_cases b4 : z ≤ ((953/4000 : ℚ) : ℝ)
  · exact row11_4 lo hi a4 b4
  have a5 := (lt_of_not_ge b4).le
  by_cases b5 : z ≤ ((11919/50000 : ℚ) : ℝ)
  · exact row11_5 lo hi a5 b5
  have a6 := (lt_of_not_ge b5).le
  by_cases b6 : z ≤ ((477/2000 : ℚ) : ℝ)
  · exact row11_6 lo hi a6 b6
  have a7 := (lt_of_not_ge b6).le
  by_cases b7 : z ≤ ((23863/100000 : ℚ) : ℝ)
  · exact row11_7 lo hi a7 b7
  have a8 := (lt_of_not_ge b7).le
  by_cases b8 : z ≤ ((191/800 : ℚ) : ℝ)
  · exact row11_8 lo hi a8 b8
  have a9 := (lt_of_not_ge b8).le
  by_cases b9 : z ≤ ((239/1000 : ℚ) : ℝ)
  · exact row11_9 lo hi a9 b9
  have a10 := (lt_of_not_ge b9).le
  by_cases b10 : z ≤ ((957/4000 : ℚ) : ℝ)
  · exact row11_10 lo hi a10 b10
  have a11 := (lt_of_not_ge b10).le
  by_cases b11 : z ≤ ((479/2000 : ℚ) : ℝ)
  · exact row11_11 lo hi a11 b11
  have a12 := (lt_of_not_ge b11).le
  by_cases b12 : z ≤ ((959/4000 : ℚ) : ℝ)
  · exact row11_12 lo hi a12 b12
  have a13 := (lt_of_not_ge b12).le
  exact row11_13 lo hi a13 (by norm_num; exact hi)

end Bellman.RightPilot.Refined.Fixed
