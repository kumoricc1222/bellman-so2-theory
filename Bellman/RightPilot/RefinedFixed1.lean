import Bellman.RightPilot.RefinedReplay

open Bellman.SO2
namespace Bellman.RightPilot.Refined.Fixed

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

private def r6_0 : Window := ⟨119/500, 953/4000, 87278290542379/100000000000000, 87292611371181/100000000000000, 48785243670601/100000000000000, 6101357430933/12500000000000⟩
private def w6_0 : S27.Gate := ⟨#[11758511471/10000000000, 4099767089/10000000000, 0, 0, 0, 102153917/200000000, 0, 0, 0, 0], 7498055061/10000000000, masks 6⟩
private theorem checked6_0 : w6_0.check r6_0.box r6_0.limit = true := by verify_refined_gate
private theorem row6_0 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((119/500 : ℚ) : ℝ) ≤ z) (b : z ≤ ((953/4000 : ℚ) : ℝ)) : Pass 6 z :=
  pass (r := r6_0) (w := w6_0) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked6_0

private def r6_1 : Window := ⟨953/4000, 477/2000, 21815991840849/25000000000000, 4363914527119/5000000000000, 48810859447463/100000000000000, 488364617883/1000000000000⟩
private def w6_1 : S27.Gate := ⟨#[11761519829/10000000000, 2048870509/5000000000, 0, 0, 0, 2551208657/5000000000, 0, 0, 0, 0], 1499568251/2000000000, masks 6⟩
private theorem checked6_1 : w6_1.check r6_1.box r6_1.limit = true := by verify_refined_gate
private theorem row6_1 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((953/4000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((477/2000 : ℚ) : ℝ)) : Pass 6 z :=
  pass (r := r6_1) (w := w6_1) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked6_1

private def r6_2 : Window := ⟨477/2000, 191/800, 3489985673323/4000000000000, 87263967363397/100000000000000, 48836461788299/100000000000000, 48862050714231/100000000000000⟩
private def w6_2 : S27.Gate := ⟨#[5882264903/5000000000, 1023929457/2500000000, 0, 0, 0, 2548566787/5000000000, 0, 0, 0, 0], 93720363/125000000, masks 6⟩
private theorem checked6_2 : w6_2.check r6_2.box r6_2.limit = true := by verify_refined_gate
private theorem row6_2 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((477/2000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((191/800 : ℚ) : ℝ)) : Pass 6 z :=
  pass (r := r6_2) (w := w6_2) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked6_2

private def r6_3 : Window := ⟨191/800, 239/1000, 87235313950257/100000000000000, 21812410458269/25000000000000, 4886205071423/10000000000000, 24443813123161/50000000000000⟩
private def w6_3 : S27.Gate := ⟨#[2353508281/2000000000, 1023424379/2500000000, 0, 0, 0, 5091844627/10000000000, 0, 0, 0, 0], 1499483683/2000000000, masks 6⟩
private theorem checked6_3 : w6_3.check r6_3.box r6_3.limit = true := by verify_refined_gate
private theorem row6_3 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((191/800 : ℚ) : ℝ) ≤ z) (b : z ≤ ((239/1000 : ℚ) : ℝ)) : Pass 6 z :=
  pass (r := r6_3) (w := w6_3) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked6_3

private def r6_4 : Window := ⟨239/1000, 957/4000, 87220983713783/100000000000000, 43617656975129/50000000000000, 48887626246321/100000000000000, 48913188405583/100000000000000⟩
private def w6_4 : S27.Gate := ⟨#[1177055463/1000000000, 1022920021/2500000000, 0, 0, 0, 5086550469/10000000000, 0, 0, 0, 0], 7497209379/10000000000, masks 6⟩
private theorem checked6_4 : w6_4.check r6_4.box r6_4.limit = true := by verify_refined_gate
private theorem row6_4 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((239/1000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((957/4000 : ℚ) : ℝ)) : Pass 6 z :=
  pass (r := r6_4) (w := w6_4) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked6_4

private def r6_5 : Window := ⟨957/4000, 479/2000, 87206651122491/100000000000000, 10902622964223/12500000000000, 24456594202791/50000000000000, 48938737212969/100000000000000⟩
private def w6_5 : S27.Gate := ⟨#[11773569487/10000000000, 4089665531/10000000000, 0, 0, 0, 1016250219/2000000000, 0, 0, 0, 0], 7497001931/10000000000, masks 6⟩
private theorem checked6_5 : w6_5.check r6_5.box r6_5.limit = true := by verify_refined_gate
private theorem row6_5 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((957/4000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((479/2000 : ℚ) : ℝ)) : Pass 6 z :=
  pass (r := r6_5) (w := w6_5) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked6_5

private def r6_6 : Window := ⟨479/2000, 959/4000, 43596158087611/50000000000000, 21801662780623/25000000000000, 6117342151621/12500000000000, 48964272689381/100000000000000⟩
private def w6_6 : S27.Gate := ⟨#[11776585977/10000000000, 127739183/312500000, 0, 0, 0, 2537973251/5000000000, 0, 0, 0, 0], 7496796069/10000000000, masks 6⟩
private theorem checked6_6 : w6_6.check r6_6.box r6_6.limit = true := by verify_refined_gate
private theorem row6_6 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((479/2000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((959/4000 : ℚ) : ℝ)) : Pass 6 z :=
  pass (r := r6_6) (w := w6_6) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked6_6

private def r6_7 : Window := ⟨959/4000, 6/25, 87177978870813/100000000000000, 87192316175223/100000000000000, 2448213634469/5000000000000, 3061862178479/6250000000000⟩
private def w6_7 : S27.Gate := ⟨#[5889802053/5000000000, 204282253/500000000, 0, 0, 0, 1014127337/2000000000, 0, 0, 0, 0], 3748295897/5000000000, masks 6⟩
private theorem checked6_7 : w6_7.check r6_7.box r6_7.limit = true := by verify_refined_gate
private theorem row6_7 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((959/4000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((6/25 : ℚ) : ℝ)) : Pass 6 z :=
  pass (r := r6_7) (w := w6_7) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked6_7

theorem group6 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25) : Pass 6 z := by
  have a0 : ((119/500 : ℚ) : ℝ) ≤ z := by norm_num; exact lo
  by_cases b0 : z ≤ ((953/4000 : ℚ) : ℝ)
  · exact row6_0 lo hi a0 b0
  have a1 := (lt_of_not_ge b0).le
  by_cases b1 : z ≤ ((477/2000 : ℚ) : ℝ)
  · exact row6_1 lo hi a1 b1
  have a2 := (lt_of_not_ge b1).le
  by_cases b2 : z ≤ ((191/800 : ℚ) : ℝ)
  · exact row6_2 lo hi a2 b2
  have a3 := (lt_of_not_ge b2).le
  by_cases b3 : z ≤ ((239/1000 : ℚ) : ℝ)
  · exact row6_3 lo hi a3 b3
  have a4 := (lt_of_not_ge b3).le
  by_cases b4 : z ≤ ((957/4000 : ℚ) : ℝ)
  · exact row6_4 lo hi a4 b4
  have a5 := (lt_of_not_ge b4).le
  by_cases b5 : z ≤ ((479/2000 : ℚ) : ℝ)
  · exact row6_5 lo hi a5 b5
  have a6 := (lt_of_not_ge b5).le
  by_cases b6 : z ≤ ((959/4000 : ℚ) : ℝ)
  · exact row6_6 lo hi a6 b6
  have a7 := (lt_of_not_ge b6).le
  exact row6_7 lo hi a7 (by norm_num; exact hi)

end Bellman.RightPilot.Refined.Fixed
