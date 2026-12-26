import Bellman.RightPilot.RefinedReplay

open Bellman.SO2
namespace Bellman.RightPilot.Refined.Fixed

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

private def r0_0 : Window := ⟨119/500, 6/25, 87177978870813/100000000000000, 87292611371181/100000000000000, 48785243670601/100000000000000, 3061862178479/6250000000000⟩
private def w0_0 : S27.Gate := ⟨#[3107953379/5000000000, 2953525263/5000000000, 0, 0, 1085673619/5000000000, 52122421/78125000, 0, 0, 0, 0], 1041352267/2000000000, masks 0⟩
private theorem checked0_0 : w0_0.check r0_0.box r0_0.limit = true := by verify_refined_gate
private theorem row0_0 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((119/500 : ℚ) : ℝ) ≤ z) (b : z ≤ ((6/25 : ℚ) : ℝ)) : Pass 0 z :=
  pass (r := r0_0) (w := w0_0) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked0_0

theorem group0 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25) : Pass 0 z := by
  have a0 : ((119/500 : ℚ) : ℝ) ≤ z := by norm_num; exact lo
  exact row0_0 lo hi a0 (by norm_num; exact hi)

private def r1_0 : Window := ⟨119/500, 6/25, 87177978870813/100000000000000, 87292611371181/100000000000000, 48785243670601/100000000000000, 3061862178479/6250000000000⟩
private def w1_0 : S27.Gate := ⟨#[351028237/625000000, 3017951571/10000000000, 25830339/400000000, 1786896731/10000000000, 738970377/5000000000, 4210487543/5000000000, 0, 0, 0, 0], 716256571/2000000000, masks 1⟩
private theorem checked1_0 : w1_0.check r1_0.box r1_0.limit = true := by verify_refined_gate
private theorem row1_0 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((119/500 : ℚ) : ℝ) ≤ z) (b : z ≤ ((6/25 : ℚ) : ℝ)) : Pass 1 z :=
  pass (r := r1_0) (w := w1_0) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked1_0

theorem group1 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25) : Pass 1 z := by
  have a0 : ((119/500 : ℚ) : ℝ) ≤ z := by norm_num; exact lo
  exact row1_0 lo hi a0 (by norm_num; exact hi)

private def r2_0 : Window := ⟨119/500, 6/25, 87177978870813/100000000000000, 87292611371181/100000000000000, 48785243670601/100000000000000, 3061862178479/6250000000000⟩
private def w2_0 : S27.Gate := ⟨#[3587630943/5000000000, 364785369/2500000000, 2432655207/10000000000, 0, 738970377/5000000000, 4210487543/5000000000, 0, 0, 0, 0], 716256571/2000000000, masks 2⟩
private theorem checked2_0 : w2_0.check r2_0.box r2_0.limit = true := by verify_refined_gate
private theorem row2_0 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((119/500 : ℚ) : ℝ) ≤ z) (b : z ≤ ((6/25 : ℚ) : ℝ)) : Pass 2 z :=
  pass (r := r2_0) (w := w2_0) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked2_0

theorem group2 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25) : Pass 2 z := by
  have a0 : ((119/500 : ℚ) : ℝ) ≤ z := by norm_num; exact lo
  exact row2_0 lo hi a0 (by norm_num; exact hi)

private def r3_0 : Window := ⟨119/500, 6/25, 87177978870813/100000000000000, 87292611371181/100000000000000, 48785243670601/100000000000000, 3061862178479/6250000000000⟩
private def w3_0 : S27.Gate := ⟨#[591094453/1000000000, 552478239/5000000000, 2102991517/10000000000, 5620348371/10000000000, 466469737/2000000000, 1947192413/5000000000, 0, 0, 0, 0], 3614171771/10000000000, masks 3⟩
private theorem checked3_0 : w3_0.check r3_0.box r3_0.limit = true := by verify_refined_gate
private theorem row3_0 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((119/500 : ℚ) : ℝ) ≤ z) (b : z ≤ ((6/25 : ℚ) : ℝ)) : Pass 3 z :=
  pass (r := r3_0) (w := w3_0) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked3_0

theorem group3 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25) : Pass 3 z := by
  have a0 : ((119/500 : ℚ) : ℝ) ≤ z := by norm_num; exact lo
  exact row3_0 lo hi a0 (by norm_num; exact hi)

private def r4_0 : Window := ⟨119/500, 6/25, 87177978870813/100000000000000, 87292611371181/100000000000000, 48785243670601/100000000000000, 3061862178479/6250000000000⟩
private def w4_0 : S27.Gate := ⟨#[10132686217/10000000000, 2633726443/10000000000, 0, 0, 332565719/625000000, 575702049/2000000000, 0, 0, 0, 0], 3282891141/5000000000, masks 4⟩
private theorem checked4_0 : w4_0.check r4_0.box r4_0.limit = true := by verify_refined_gate
private theorem row4_0 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((119/500 : ℚ) : ℝ) ≤ z) (b : z ≤ ((6/25 : ℚ) : ℝ)) : Pass 4 z :=
  pass (r := r4_0) (w := w4_0) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked4_0

theorem group4 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25) : Pass 4 z := by
  have a0 : ((119/500 : ℚ) : ℝ) ≤ z := by norm_num; exact lo
  exact row4_0 lo hi a0 (by norm_num; exact hi)

private def r5_0 : Window := ⟨119/500, 6/25, 87177978870813/100000000000000, 87292611371181/100000000000000, 48785243670601/100000000000000, 3061862178479/6250000000000⟩
private def w5_0 : S27.Gate := ⟨#[4960867343/5000000000, 0, 0, 153174731/2500000000, 6697521871/10000000000, 233376183/625000000, 0, 0, 0, 0], 8887953/15625000, masks 5⟩
private theorem checked5_0 : w5_0.check r5_0.box r5_0.limit = true := by verify_refined_gate
private theorem row5_0 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((119/500 : ℚ) : ℝ) ≤ z) (b : z ≤ ((6/25 : ℚ) : ℝ)) : Pass 5 z :=
  pass (r := r5_0) (w := w5_0) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked5_0

theorem group5 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25) : Pass 5 z := by
  have a0 : ((119/500 : ℚ) : ℝ) ≤ z := by norm_num; exact lo
  exact row5_0 lo hi a0 (by norm_num; exact hi)

private def r7_0 : Window := ⟨119/500, 6/25, 87177978870813/100000000000000, 87292611371181/100000000000000, 48785243670601/100000000000000, 3061862178479/6250000000000⟩
private def w7_0 : S27.Gate := ⟨#[4728717759/5000000000, 0, 0, 5335007773/10000000000, 0, 6173531119/10000000000, 0, 0, 0, 0], 7085750783/10000000000, masks 7⟩
private theorem checked7_0 : w7_0.check r7_0.box r7_0.limit = true := by verify_refined_gate
private theorem row7_0 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((119/500 : ℚ) : ℝ) ≤ z) (b : z ≤ ((6/25 : ℚ) : ℝ)) : Pass 7 z :=
  pass (r := r7_0) (w := w7_0) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked7_0

theorem group7 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25) : Pass 7 z := by
  have a0 : ((119/500 : ℚ) : ℝ) ≤ z := by norm_num; exact lo
  exact row7_0 lo hi a0 (by norm_num; exact hi)

private def r8_0 : Window := ⟨119/500, 6/25, 87177978870813/100000000000000, 87292611371181/100000000000000, 48785243670601/100000000000000, 3061862178479/6250000000000⟩
private def w8_0 : S27.Gate := ⟨#[13429635561/10000000000, 0, 0, 150726777/200000000, 0, 0, 0, 0, 0, 0], 8969656527/10000000000, masks 8⟩
private theorem checked8_0 : w8_0.check r8_0.box r8_0.limit = true := by verify_refined_gate
private theorem row8_0 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((119/500 : ℚ) : ℝ) ≤ z) (b : z ≤ ((6/25 : ℚ) : ℝ)) : Pass 8 z :=
  pass (r := r8_0) (w := w8_0) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked8_0

theorem group8 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25) : Pass 8 z := by
  have a0 : ((119/500 : ℚ) : ℝ) ≤ z := by norm_num; exact lo
  exact row8_0 lo hi a0 (by norm_num; exact hi)

private def r9_0 : Window := ⟨119/500, 6/25, 87177978870813/100000000000000, 87292611371181/100000000000000, 48785243670601/100000000000000, 3061862178479/6250000000000⟩
private def w9_0 : S27.Gate := ⟨#[1810510103/1250000000, 0, 0, 5348492939/10000000000, 0, 0, 0, 0, 0, 1133400647/10000000000], 9815513953/10000000000, masks 9⟩
private theorem checked9_0 : w9_0.check r9_0.box r9_0.limit = true := by verify_refined_gate
private theorem row9_0 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25)
    (a : ((119/500 : ℚ) : ℝ) ≤ z) (b : z ≤ ((6/25 : ℚ) : ℝ)) : Pass 9 z :=
  pass (r := r9_0) (w := w9_0) lo hi a b (by decide +kernel) (by decide +kernel) rfl checked9_0

theorem group9 {z : ℝ} (lo : 119/500 ≤ z) (hi : z ≤ 6/25) : Pass 9 z := by
  have a0 : ((119/500 : ℚ) : ℝ) ≤ z := by norm_num; exact lo
  exact row9_0 lo hi a0 (by norm_num; exact hi)

end Bellman.RightPilot.Refined.Fixed
