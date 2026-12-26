import Bellman.RightPilot.Arc25.ZCompare
import Bellman.RightPilot.ExtensionDeriv

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Arc25

/-- Supporting line of the Euclidean norm of `(√c * t, √d)`. -/
private theorem sqrt_tangent {c d r v : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : 0 < Real.sqrt (c*r^2+d)) :
    Real.sqrt (c*r^2+d) + (c*r / Real.sqrt (c*r^2+d))*(v-r) ≤
      Real.sqrt (c*v^2+d) := by
  have hr2 := Real.sq_sqrt (add_nonneg (mul_nonneg hc (sq_nonneg r)) hd)
  have hv2 := Real.sq_sqrt (add_nonneg (mul_nonneg hc (sq_nonneg v)) hd)
  have hnon := mul_nonneg (Real.sqrt_nonneg (c*r^2+d)) (Real.sqrt_nonneg (c*v^2+d))
  have hsq : (c*r*v+d)^2 ≤ (Real.sqrt (c*r^2+d)*Real.sqrt (c*v^2+d))^2 := by
    rw [mul_pow, hr2, hv2]
    nlinarith only [mul_nonneg (mul_nonneg hc hd) (sq_nonneg (v-r))]
  have hle : c*r*v+d ≤ Real.sqrt (c*r^2+d)*Real.sqrt (c*v^2+d) := by
    nlinarith only [hsq, hnon]
  have he : (Real.sqrt (c*r^2+d) + (c*r / Real.sqrt (c*r^2+d))*(v-r)) *
      Real.sqrt (c*r^2+d) = c*r*v+d := by
    field_simp
    nlinarith only [hr2]
  apply (mul_le_mul_iff_of_pos_right hr).mp
  rw [he]
  simpa only [mul_comm] using hle

/-- The root realizes a global minimum of the scalar length at fixed parameter. -/
theorem totalLength_le_at {z : ℝ} (hz : 0 < z) (hz' : z < 3/4) (v : ℝ) :
    totalLength z ≤ 2*A0 z v + B0 z v := by
  have hz1 : z ≤ 1 := by linarith only [hz']
  let r := yRoot z
  have ha : 0 < A0 z r := A0_pos hz hz1 r
  have hb : 0 < B0 z r := B0_pos hz hz' r
  have h1 : A0 z r + (z*r / A0 z r)*(v-r) ≤ A0 z v := by
    simpa only [A0] using sqrt_tangent hz.le (sq_nonneg (d z)) ha (v := v)
  have h2 : B0 z r + ((r-legA z*k z) / B0 z r)*(v-r) ≤ B0 z v := by
    have hh := sqrt_tangent (c := (1:ℝ)) (d := z*(k z)^2) (r := r-legA z*k z)
      (v := v-legA z*k z) (by norm_num) (mul_nonneg hz.le (sq_nonneg _))
      (show 0 < Real.sqrt (1*(r-legA z*k z)^2+z*(k z)^2) by simpa [B0] using hb)
    simpa only [B0, one_mul, sub_sub_sub_cancel_right] using hh
  have hf : 2*z*r / A0 z r + (r-legA z*k z) / B0 z r = 0 := (yRoot_spec hz hz').2
  unfold totalLength
  change 2*A0 z r+B0 z r ≤ _
  have he : 2*((z*r / A0 z r)*(v-r)) + ((r-legA z*k z) / B0 z r)*(v-r) = 0 := by
    calc
      _ = (2*z*r / A0 z r + (r-legA z*k z) / B0 z r)*(v-r) := by ring
      _ = 0 := by rw [hf, zero_mul]
  linarith only [h1,h2,he]

private theorem squares {z v : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    A0 z v ^ 2 = z*(v^2-1)+2-2*legA z ∧
    B0 z v ^ 2 = (v-2)^2+1+4*z*(v-1)+2*(v-2)*legA z := by
  have ha := legA_sq hz'
  have hak : legA z * k z = 2*(1-z)-legA z := by unfold k; nlinarith only [ha]
  have hk : k z ^ 2 = 5-4*z-4*legA z := by unfold k; nlinarith only [ha]
  constructor
  · rw [A0_sq hz, d]; nlinarith only [ha]
  · rw [B0_sq hz, hak, hk]
    nlinarith only [ha]

private theorem size_bounds {z v : ℝ} (hz : z ∈ Icc (2377/10000 : ℝ) (119/500))
    (hv : v ∈ Icc (279/1000 : ℝ) (281/1000)) :
    (8729/10000:ℝ) ≤ legA z ∧ legA z ≤ 8731/10000 ∧
    (185/1000:ℝ) ≤ A0 z v ∧ B0 z v ≤ 522/1000 := by
  have hz0 : 0 < z := by linarith only [hz.1]
  have hz1 : z ≤ 1 := by linarith only [hz.2]
  have ha := legA_sq hz1
  have ha0 : 0 ≤ legA z := Real.sqrt_nonneg _
  have hal : (8729/10000:ℝ) ≤ legA z := by nlinarith only [ha,ha0,hz.2]
  have hau : legA z ≤ (8731/10000:ℝ) := by nlinarith only [ha,ha0,hz.1]
  have hk : (k z)^2 = 5-4*z-4*legA z := by unfold k; nlinarith only [ha]
  have hak : legA z*k z = 2*(1-z)-legA z := by unfold k; nlinarith only [ha]
  have hd : (0:ℝ) ≤ 1-legA z := by linarith only [hau]
  have hd' : (1269/10000:ℝ) ≤ 1-legA z := by linarith only [hau]
  have hd2 := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1269/10000) hd).mpr hd'
  have hv2 := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 279/1000)
    (by linarith only [hv.1] : 0 ≤ v)).mpr hv.1
  have hzv : (2377/10000:ℝ)*(279/1000)^2 ≤ z*v^2 :=
    mul_le_mul hz.1 hv2 (by positivity) hz0.le
  have hA : (185/1000:ℝ) ≤ A0 z v := by
    have hs := A0_sq hz0.le v
    have hp := (A0_pos hz0 hz1 v).le
    unfold d at hs
    nlinarith only [hs, hp, hd2, hzv]
  have hdel : 0 ≤ 2*(1-z)-legA z-v := by linarith only [hz.2, hau, hv.2]
  have hdel' : 2*(1-z)-legA z-v ≤ (3727/10000:ℝ) := by linarith only [hz.1, hal, hv.1]
  have hd2' := (sq_le_sq₀ hdel (by norm_num : (0:ℝ) ≤ 3727/10000)).mpr hdel'
  have hk' : (k z)^2 ≤ (558/1000:ℝ) := by rw [hk]; linarith only [hz.1,hal]
  have hzk : z*(k z)^2 ≤ (119/500:ℝ)*(558/1000) :=
    mul_le_mul hz.2 hk' (sq_nonneg _) (by norm_num)
  have hB : B0 z v ≤ (522/1000:ℝ) := by
    have hs := B0_sq hz0.le v
    rw [hak] at hs
    have hp := (B0_pos hz0 (by linarith only [hz.2]) v).le
    nlinarith only [hs, hp, hd2', hzk]
  exact ⟨hal,hau,hA,hB⟩

private theorem fixed_length_slope {x y v : ℝ}
    (hx : x ∈ Icc (2377/10000 : ℝ) (119/500))
    (hy : y ∈ Icc (2377/10000 : ℝ) (119/500)) (hxy : x ≤ y)
    (hv : v ∈ Icc (279/1000 : ℝ) (281/1000)) :
    2*A0 y v+B0 y v - (2*A0 x v+B0 x v) ≤ (2/5:ℝ)*(y-x) := by
  have bx := size_bounds hx hv
  have by' := size_bounds hy hv
  have hs : (17458/10000:ℝ) ≤ legA x + legA y := by linarith only [bx.1,by'.1]
  have hs0 : 0 < legA x + legA y := by linarith only [hs]
  have hdx : 0 ≤ y-x := sub_nonneg.mpr hxy
  have hv2 := (sq_le_sq₀ (by linarith only [hv.1] : 0 ≤ v)
    (by norm_num : (0:ℝ) ≤ 281/1000)).mpr hv.2
  have hca : v^2-1+2/(legA x+legA y) ≤ (62/100:ℝ)*(A0 x v+A0 y v) := by
    have ht : 2/(legA x+legA y) ≤ (2:ℝ)/(17458/10000) := by gcongr
    linarith only [ht,hv2,bx.2.2.1,by'.2.2.1]
  have hcb : 4*(v-1)-2*(v-2)/(legA x+legA y) ≤
      -(84/100:ℝ)*(B0 x v+B0 y v) := by
    have ht : 2*(2-v)/(legA x+legA y) ≤ (2*(2-279/1000):ℝ)/(17458/10000) := by
      apply (div_le_div_iff₀ hs0 (by norm_num : (0:ℝ) < 17458/10000)).2
      linarith only [hs, hv.1]
    rw [show 4*(v-1)-2*(v-2)/(legA x+legA y) =
      4*(v-1)+2*(2-v)/(legA x+legA y) by ring]
    linarith only [ht,hv.2,bx.2.2.2,by'.2.2.2]
  have hdiff : legA x-legA y = (y-x)/(legA x+legA y) := by
    apply (eq_div_iff hs0.ne').2
    nlinarith only [legA_sq (show x ≤ 1 by linarith only [hx.2]),
      legA_sq (show y ≤ 1 by linarith only [hy.2])]
  have sx := squares (v := v) (show 0 ≤ x by linarith only [hx.1])
    (show x ≤ 1 by linarith only [hx.2])
  have sy := squares (v := v) (show 0 ≤ y by linarith only [hy.1])
    (show y ≤ 1 by linarith only [hy.2])
  have ha : (A0 y v-A0 x v)*(A0 x v+A0 y v) =
      (y-x)*(v^2-1+2/(legA x+legA y)) := by
    calc
      _ = A0 y v ^ 2 - A0 x v ^ 2 := by ring
      _ = (y-x)*(v^2-1)+2*(legA x-legA y) := by rw [sx.1,sy.1]; ring
      _ = _ := by rw [hdiff]; ring
  have hb : (B0 y v-B0 x v)*(B0 x v+B0 y v) =
      (y-x)*(4*(v-1)-2*(v-2)/(legA x+legA y)) := by
    calc
      _ = B0 y v ^ 2 - B0 x v ^ 2 := by ring
      _ = 4*(y-x)*(v-1)-2*(v-2)*(legA x-legA y) := by rw [sx.2,sy.2]; ring
      _ = _ := by rw [hdiff]; ring
  have ha' : A0 y v-A0 x v ≤ (62/100:ℝ)*(y-x) := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < A0 x v+A0 y v by linarith only [bx.2.2.1,by'.2.2.1])).mp
    rw [mul_comm (A0 x v+A0 y v), ha]
    nlinarith only [mul_le_mul_of_nonneg_left hca hdx]
  have hb' : B0 y v-B0 x v ≤ -(84/100:ℝ)*(y-x) := by
    apply (mul_le_mul_iff_of_pos_left (show 0 < B0 x v+B0 y v from
      add_pos (B0_pos (by linarith only [hx.1]) (by linarith only [hx.2]) v)
        (B0_pos (by linarith only [hy.1]) (by linarith only [hy.2]) v))).mp
    rw [mul_comm (B0 x v+B0 y v), hb]
    nlinarith only [mul_le_mul_of_nonneg_left hcb hdx]
  linarith only [ha',hb']

/-- The optimal scalar length has upper secant slope at most `2/5`. -/
theorem totalLength_upper_secant {x y : ℝ}
    (hx : x ∈ Icc (2377/10000 : ℝ) (119/500))
    (hy : y ∈ Icc (2377/10000 : ℝ) (119/500)) (hxy : x ≤ y) :
    totalLength y - totalLength x ≤ (2/5:ℝ)*(y-x) := by
  have hanti := Bellman.RightPilot.ExtensionDeriv.yRoot_strictAntiOn.antitoneOn
  have hv : yRoot x ∈ Icc (279/1000 : ℝ) (281/1000) := by
    have hx' : x ∈ Icc (2377/10000 : ℝ) (1/4) := ⟨hx.1, by linarith only [hx.2]⟩
    have he₁ : (2377/10000:ℝ) ∈ Icc (2377/10000 : ℝ) (1/4) := by norm_num
    have he₂ : (119/500:ℝ) ∈ Icc (2377/10000 : ℝ) (1/4) := by norm_num
    exact ⟨by linarith only [hanti hx' he₂ hx.2, right_y.1],
      by linarith only [hanti he₁ hx' hx.1, left_y.2]⟩
  have hm := totalLength_le_at (show 0 < y by linarith only [hy.1])
    (show y < 3/4 by linarith only [hy.2]) (yRoot x)
  have hs := fixed_length_slope hx hy hxy hv
  change 2*A0 y (yRoot x)+B0 y (yRoot x) - totalLength x ≤ _ at hs
  linarith only [hm,hs]

end Bellman.RightPilot.Arc25
