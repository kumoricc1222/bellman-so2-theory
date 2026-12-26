import Bellman.RightPilot.Arc25.ZSlope

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Arc25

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

private theorem size_bounds {z v : ℝ} (hz : z ∈ Icc (237/1000 : ℝ) (119/500))
    (hv : v ∈ Icc (278/1000 : ℝ) (282/1000)) :
    (8729/10000:ℝ) ≤ legA z ∧ legA z ≤ 8735/10000 ∧
    (184/1000:ℝ) ≤ A0 z v ∧ B0 z v ≤ 524/1000 := by
  have hz0 : 0 < z := by linarith only [hz.1]
  have hz1 : z ≤ 1 := by linarith only [hz.2]
  have ha := legA_sq hz1
  have ha0 : 0 ≤ legA z := Real.sqrt_nonneg _
  have hal : (8729/10000:ℝ) ≤ legA z := by nlinarith only [ha,ha0,hz.2]
  have hau : legA z ≤ (8735/10000:ℝ) := by nlinarith only [ha,ha0,hz.1]
  have hk : (k z)^2 = 5-4*z-4*legA z := by unfold k; nlinarith only [ha]
  have hak : legA z*k z = 2*(1-z)-legA z := by unfold k; nlinarith only [ha]
  have hd : (0:ℝ) ≤ 1-legA z := by linarith only [hau]
  have hd' : (1265/10000:ℝ) ≤ 1-legA z := by linarith only [hau]
  have hd2 := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1265/10000) hd).mpr hd'
  have hv2 := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 278/1000)
    (by linarith only [hv.1] : 0 ≤ v)).mpr hv.1
  have hzv : (237/1000:ℝ)*(278/1000)^2 ≤ z*v^2 :=
    mul_le_mul hz.1 hv2 (by positivity) hz0.le
  have hA : (184/1000:ℝ) ≤ A0 z v := by
    have hs := A0_sq hz0.le v
    have hp := (A0_pos hz0 hz1 v).le
    unfold d at hs
    nlinarith only [hs, hp, hd2, hzv]
  have hdel : 0 ≤ 2*(1-z)-legA z-v := by linarith only [hz.2, hau, hv.2]
  have hdel' : 2*(1-z)-legA z-v ≤ (3751/10000:ℝ) := by linarith only [hz.1, hal, hv.1]
  have hd2' := (sq_le_sq₀ hdel (by norm_num : (0:ℝ) ≤ 3751/10000)).mpr hdel'
  have hk' : (k z)^2 ≤ (561/1000:ℝ) := by rw [hk]; linarith only [hz.1,hal]
  have hzk : z*(k z)^2 ≤ (119/500:ℝ)*(561/1000) :=
    mul_le_mul hz.2 hk' (sq_nonneg _) (by norm_num)
  have hB : B0 z v ≤ (524/1000:ℝ) := by
    have hs := B0_sq hz0.le v
    rw [hak] at hs
    have hp := (B0_pos hz0 (by linarith only [hz.2]) v).le
    nlinarith only [hs, hp, hd2', hzk]
  exact ⟨hal,hau,hA,hB⟩

private theorem fixed_length_slope {x y v : ℝ}
    (hx : x ∈ Icc (237/1000 : ℝ) (119/500))
    (hy : y ∈ Icc (237/1000 : ℝ) (119/500)) (hxy : x ≤ y)
    (hv : v ∈ Icc (278/1000 : ℝ) (282/1000)) :
    2*A0 y v+B0 y v - (2*A0 x v+B0 x v) ≤ (2/5:ℝ)*(y-x) := by
  have bx := size_bounds hx hv
  have by' := size_bounds hy hv
  have hs : (17458/10000:ℝ) ≤ legA x + legA y := by linarith only [bx.1,by'.1]
  have hs0 : 0 < legA x + legA y := by linarith only [hs]
  have hdx : 0 ≤ y-x := sub_nonneg.mpr hxy
  have hv2 := (sq_le_sq₀ (by linarith only [hv.1] : 0 ≤ v)
    (by norm_num : (0:ℝ) ≤ 282/1000)).mpr hv.2
  have hca : v^2-1+2/(legA x+legA y) ≤ (62/100:ℝ)*(A0 x v+A0 y v) := by
    have ht : 2/(legA x+legA y) ≤ (2:ℝ)/(17458/10000) := by gcongr
    linarith only [ht,hv2,bx.2.2.1,by'.2.2.1]
  have hcb : 4*(v-1)-2*(v-2)/(legA x+legA y) ≤
      -(84/100:ℝ)*(B0 x v+B0 y v) := by
    have ht : 2*(2-v)/(legA x+legA y) ≤ (2*(2-278/1000):ℝ)/(17458/10000) := by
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


private def polynomial (a v : ℝ) : ℝ :=
  let z := 1-a^2
  let k := 2*a-1
  (2*z*v)^2*((v-a*k)^2+z*k^2) - (a*k-v)^2*(z*v^2+(1-a)^2)

private theorem polynomial_link {z v : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    polynomial (legA z) v = (2*z*v)^2*(B0 z v)^2 -
      (legA z*k z-v)^2*(A0 z v)^2 := by
  have ha := legA_sq hz'
  have he : 1-legA z ^ 2 = z := by linarith only [ha]
  rw [A0_sq hz, B0_sq hz]
  unfold polynomial d k
  rw [he]

set_option maxHeartbeats 0 in
private theorem poly_neg {a : ℝ} (ha : a ∈ Icc (8729/10000 : ℝ) (8735/10000)) :
    0 < -polynomial a (278/1000) := by
  let u := (a-8729/10000)/(6/10000)
  let w := (8735/10000-a)/(6/10000)
  have hu : 0 ≤ u := by dsimp [u]; linarith only [ha.1]
  have hw : 0 ≤ w := by dsimp [w]; linarith only [ha.2]
  have huw : u+w = 1 := by dsimp [u,w]; ring
  have he : -polynomial a (278/1000) =
      (197876771632198392730349137/3906250000000000000000000000000:ℝ) * u^0 * w^6 +
      (130881302573529587003539773/390625000000000000000000000000:ℝ) * u^1 * w^5 +
      (28605229787373956918934339/31250000000000000000000000000:ℝ) * u^2 * w^4 +
      (2068807434204707328851759/1562500000000000000000000000:ℝ) * u^3 * w^3 +
      (1338275871520130145104211/1250000000000000000000000000:ℝ) * u^4 * w^2 +
      (287036613643267448172573/625000000000000000000000000:ℝ) * u^5 * w^1 +
      (20426742589640738697313/250000000000000000000000000:ℝ) * u^6 * w^0 := by
    dsimp [polynomial,u,w]
    ring
  rw [he]
  rcases hu.eq_or_lt with h | h
  · have hw' : w = 1 := by linarith only [huw, h]
    rw [← h, hw']
    norm_num
  · positivity

set_option maxHeartbeats 0 in
private theorem poly_pos {a : ℝ} (ha : a ∈ Icc (8729/10000 : ℝ) (8735/10000)) :
    0 < polynomial a (282/1000) := by
  let u := (a-8729/10000)/(6/10000)
  let w := (8735/10000-a)/(6/10000)
  have hu : 0 ≤ u := by dsimp [u]; linarith only [ha.1]
  have hw : 0 ≤ w := by dsimp [w]; linarith only [ha.2]
  have huw : u+w = 1 := by dsimp [u,w]; ring
  have he : polynomial a (282/1000) =
      (124327058478438128701002471/1953125000000000000000000000000:ℝ) * u^0 * w^6 +
      (68319425071589144940726309/195312500000000000000000000000:ℝ) * u^1 * w^5 +
      (12409547209258751620239537/15625000000000000000000000000:ℝ) * u^2 * w^4 +
      (743749211854429976576547/781250000000000000000000000:ℝ) * u^3 * w^3 +
      (396158499895068132101613/625000000000000000000000000:ℝ) * u^4 * w^2 +
      (69221797976944722377709/312500000000000000000000000:ℝ) * u^5 * w^1 +
      (3948015737600042201379/125000000000000000000000000:ℝ) * u^6 * w^0 := by
    dsimp [polynomial,u,w]
    ring
  rw [he]
  rcases hu.eq_or_lt with h | h
  · have hw' : w = 1 := by linarith only [huw, h]
    rw [← h, hw']
    norm_num
  · positivity

private theorem F_neg_poly {z v : ℝ} (hz : 0 < z) (hz' : z < 3/4) (_hv : 0 < v)
    (hk : 0 < legA z*k z-v) (hp : polynomial (legA z) v < 0) : F z v < 0 := by
  have ha := A0_pos hz (by linarith only [hz']) v
  have hb := B0_pos hz hz' v
  rw [polynomial_link hz.le (by linarith only [hz'])] at hp
  have h : 2*z*v*B0 z v < (legA z*k z-v)*A0 z v := by
    nlinarith only [hp, mul_pos (mul_pos (by positivity : 0 < 2*z*v) hb) ha,
      mul_pos hk ha, mul_pos (by positivity : 0 < 2*z*v) hb]
  unfold F
  rw [div_add_div _ _ ha.ne' hb.ne']
  apply div_neg_of_neg_of_pos _ (mul_pos ha hb)
  linarith only [h]

private theorem F_pos_poly {z v : ℝ} (hz : 0 < z) (hz' : z < 3/4) (hv : 0 < v)
    (hk : 0 < legA z*k z-v) (hp : 0 < polynomial (legA z) v) : 0 < F z v := by
  have ha := A0_pos hz (by linarith only [hz']) v
  have hb := B0_pos hz hz' v
  rw [polynomial_link hz.le (by linarith only [hz'])] at hp
  have h : (legA z*k z-v)*A0 z v < 2*z*v*B0 z v := by
    nlinarith only [hp, mul_pos hk ha, mul_pos (by positivity : 0 < 2*z*v) hb]
  unfold F
  rw [div_add_div _ _ ha.ne' hb.ne']
  apply div_pos _ (mul_pos ha hb)
  linarith only [h]

theorem yRoot_shared_bounds {z : ℝ} (hz : z ∈ Icc (237/1000 : ℝ) (119/500)) :
    yRoot z ∈ Icc (278/1000 : ℝ) (282/1000) := by
  have hz0 : 0 < z := by linarith only [hz.1]
  have hz1 : z < 3/4 := by linarith only [hz.2]
  have ha := legA_sq (by linarith only [hz1] : z ≤ 1)
  have ha0 : 0 ≤ legA z := Real.sqrt_nonneg _
  have hal : (8729/10000:ℝ) ≤ legA z := by nlinarith only [ha,ha0,hz.2]
  have hau : legA z ≤ (8735/10000:ℝ) := by nlinarith only [ha,ha0,hz.1]
  have hak : legA z * k z = 2*(1-z)-legA z := by unfold k; nlinarith only [ha]
  have h0 : F z (278/1000) < 0 := F_neg_poly hz0 hz1 (by norm_num)
    (by rw [hak]; linarith only [hz.2,hau]) (by
      have h := poly_neg (a := legA z) ⟨hal,hau⟩
      norm_num only at h ⊢
      linarith only [h])
  have h1 : 0 < F z (282/1000) := F_pos_poly hz0 hz1 (by norm_num)
    (by rw [hak]; linarith only [hz.2,hau]) (poly_pos ⟨hal,hau⟩)
  have hm := F_strictMono hz0 hz1
  have he := (yRoot_spec hz0 hz1).2
  exact ⟨hm.le_iff_le.mp (by rw [he]; exact h0.le),
    hm.le_iff_le.mp (by rw [he]; exact h1.le)⟩

/-- Upper secant bound on the entire shared parameter interval. -/
theorem totalLength_shared_upper_secant {x y : ℝ}
    (hx : x ∈ Icc (237/1000 : ℝ) (119/500))
    (hy : y ∈ Icc (237/1000 : ℝ) (119/500)) (hxy : x ≤ y) :
    totalLength y - totalLength x ≤ (2/5:ℝ)*(y-x) := by
  have hm := totalLength_le_at (show 0 < y by linarith only [hy.1])
    (show y < 3/4 by linarith only [hy.2]) (yRoot x)
  have hs := fixed_length_slope hx hy hxy (yRoot_shared_bounds hx)
  change 2*A0 y (yRoot x)+B0 y (yRoot x) - totalLength x ≤ _ at hs
  linarith only [hm,hs]

end Bellman.RightPilot.Arc25
