import Bellman.RightPilot.RefinedReplay

open Bellman.SO2
namespace Bellman.RightPilot.Refined.Fixed

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

private def r10_0 : Window := ⟨119/500, 23813/100000, 17457032966687/20000000000000, 87292611371181/100000000000000, 48785243670601/100000000000000, 48798565552689/100000000000000⟩
private def w10_0 : S27.Gate := ⟨#[2727356513/2000000000, 0, 0, 95107833/156250000, 0, 0, 1242290533/10000000000, 0, 0, 0], 1193176961/1250000000, masks 10⟩
private theorem checked10_0 : w10_0.check r10_0.box r10_0.limit = true := by verify_refined_gate
private theorem row10_0 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((119/500 : ℚ) : ℝ) ≤ z) (b : z ≤ ((23813/100000 : ℚ) : ℝ)) : Pass 10 z :=
  pass (r := r10_0) (w := w10_0) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked10_0

private def r10_1 : Window := ⟨23813/100000, 953/4000, 87278290542379/100000000000000, 21821291208359/25000000000000, 3049910347043/6250000000000, 6101357430933/12500000000000⟩
private def w10_1 : S27.Gate := ⟨#[13639639111/10000000000, 0, 0, 3042118759/5000000000, 0, 0, 1239863819/10000000000, 0, 0, 0], 23862451/25000000, masks 10⟩
private theorem checked10_1 : w10_1.check r10_1.box r10_1.limit = true := by verify_refined_gate
private theorem row10_1 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((23813/100000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((953/4000 : ℚ) : ℝ)) : Pass 10 z :=
  pass (r := r10_1) (w := w10_1) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked10_1

private def r10_2 : Window := ⟨953/4000, 477/2000, 21815991840849/25000000000000, 4363914527119/5000000000000, 48810859447463/100000000000000, 488364617883/1000000000000⟩
private def w10_2 : S27.Gate := ⟨#[341128061/250000000, 0, 0, 6080444549/10000000000, 0, 0, 1236111173/10000000000, 0, 0, 0], 2386240751/2500000000, masks 10⟩
private theorem checked10_2 : w10_2.check r10_2.box r10_2.limit = true := by verify_refined_gate
private theorem row10_2 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((953/4000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((477/2000 : ℚ) : ℝ)) : Pass 10 z :=
  pass (r := r10_2) (w := w10_2) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked10_2

private def r10_3 : Window := ⟨477/2000, 191/800, 3489985673323/4000000000000, 87263967363397/100000000000000, 48836461788299/100000000000000, 48862050714231/100000000000000⟩
private def w10_3 : S27.Gate := ⟨#[1365130817/1000000000, 0, 0, 6074988339/10000000000, 0, 0, 1231084699/10000000000, 0, 0, 0], 1908843933/2000000000, masks 10⟩
private theorem checked10_3 : w10_3.check r10_3.box r10_3.limit = true := by verify_refined_gate
private theorem row10_3 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((477/2000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((191/800 : ℚ) : ℝ)) : Pass 10 z :=
  pass (r := r10_3) (w := w10_3) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked10_3

private def r10_4 : Window := ⟨191/800, 239/1000, 87235313950257/100000000000000, 21812410458269/25000000000000, 4886205071423/10000000000000, 24443813123161/50000000000000⟩
private def w10_4 : S27.Gate := ⟨#[6828747303/5000000000, 0, 0, 6069525221/10000000000, 0, 0, 1226063721/10000000000, 0, 0, 0], 4771738281/5000000000, masks 10⟩
private theorem checked10_4 : w10_4.check r10_4.box r10_4.limit = true := by verify_refined_gate
private theorem row10_4 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((191/800 : ℚ) : ℝ) ≤ z) (b : z ≤ ((239/1000 : ℚ) : ℝ)) : Pass 10 z :=
  pass (r := r10_4) (w := w10_4) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked10_4

private def r10_5 : Window := ⟨239/1000, 479/2000, 87206651122491/100000000000000, 43617656975129/50000000000000, 48887626246321/100000000000000, 48938737212969/100000000000000⟩
private def w10_5 : S27.Gate := ⟨#[26712879/19531250, 0, 0, 3028893471/5000000000, 0, 0, 607002097/5000000000, 0, 0, 0], 9544533669/10000000000, masks 10⟩
private theorem checked10_5 : w10_5.check r10_5.box r10_5.limit = true := by verify_refined_gate
private theorem row10_5 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((239/1000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((479/2000 : ℚ) : ℝ)) : Pass 10 z :=
  pass (r := r10_5) (w := w10_5) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked10_5

private def r10_6 : Window := ⟨479/2000, 6/25, 87177978870813/100000000000000, 21801662780623/25000000000000, 6117342151621/12500000000000, 3061862178479/6250000000000⟩
private def w10_6 : S27.Gate := ⟨#[6840188553/5000000000, 0, 0, 189095513/312500000, 0, 0, 604376407/5000000000, 0, 0, 0], 4770916461/5000000000, masks 10⟩
private theorem checked10_6 : w10_6.check r10_6.box r10_6.limit = true := by verify_refined_gate
private theorem row10_6 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((479/2000 : ℚ) : ℝ) ≤ z) (b : z ≤ ((6/25 : ℚ) : ℝ)) : Pass 10 z :=
  pass (r := r10_6) (w := w10_6) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked10_6

theorem group10 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25) : Pass 10 z := by
  have a0 : ((119/500 : ℚ) : ℝ) ≤ z := by norm_num; exact lo
  by_cases b0 : z ≤ ((23813/100000 : ℚ) : ℝ)
  · exact row10_0 lo hi a0 b0
  have a1 := (lt_of_not_ge b0).le
  by_cases b1 : z ≤ ((953/4000 : ℚ) : ℝ)
  · exact row10_1 lo hi a1 b1
  have a2 := (lt_of_not_ge b1).le
  by_cases b2 : z ≤ ((477/2000 : ℚ) : ℝ)
  · exact row10_2 lo hi a2 b2
  have a3 := (lt_of_not_ge b2).le
  by_cases b3 : z ≤ ((191/800 : ℚ) : ℝ)
  · exact row10_3 lo hi a3 b3
  have a4 := (lt_of_not_ge b3).le
  by_cases b4 : z ≤ ((239/1000 : ℚ) : ℝ)
  · exact row10_4 lo hi a4 b4
  have a5 := (lt_of_not_ge b4).le
  by_cases b5 : z ≤ ((479/2000 : ℚ) : ℝ)
  · exact row10_5 lo hi a5 b5
  have a6 := (lt_of_not_ge b5).le
  exact row10_6 lo hi a6 (by norm_num; exact hi)

end Bellman.RightPilot.Refined.Fixed
