import Bellman.RightPilot.Arc25.ZContinuous

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.Arc25

private theorem scalar_squares {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (y : ℝ) :
    legA z * k z = 2*(1-z)-legA z ∧
    A0 z y ^ 2 = z*y^2 + 2-z-2*legA z ∧
    B0 z y ^ 2 = (y-(2*(1-z)-legA z))^2 + z*(5-4*z-4*legA z) := by
  have ha := legA_sq hz'
  have hak : legA z * k z = 2*(1-z)-legA z := by unfold k; nlinarith only [ha]
  have hk : k z ^ 2 = 5-4*z-4*legA z := by unfold k; nlinarith only [ha]
  refine ⟨hak, ?_, ?_⟩
  · rw [A0_sq hz, d]
    nlinarith only [ha]
  · rw [B0_sq hz, hak, hk]

private theorem F_neg_box {z y a b c : ℝ} (hz : 0 < z) (hz' : z < 3/4)
    (hy : 0 ≤ y) (ha : 0 ≤ a) (_hb : 0 < b)
    (hA : a ≤ A0 z y) (hB : B0 z y ≤ b)
    (hc : c ≤ legA z * k z - y) (hc0 : 0 ≤ c)
    (h : 2*z*y*b < c*a) : F z y < 0 := by
  have hA0 := A0_pos hz (by linarith only [hz']) y
  have hB0 := B0_pos hz hz' y
  have h1 : 2*z*y*B0 z y ≤ 2*z*y*b :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have h2 : c*a ≤ (legA z*k z-y)*A0 z y :=
    mul_le_mul hc hA ha (by linarith only [hc, hc0])
  unfold F
  rw [div_add_div _ _ hA0.ne' hB0.ne']
  apply div_neg_of_neg_of_pos _ (mul_pos hA0 hB0)
  linarith only [h1, h2, h]

private theorem F_pos_box {z y a b c : ℝ} (hz : 0 < z) (hz' : z < 3/4)
    (hy : 0 ≤ y) (_ha : 0 < a) (_hb : 0 ≤ b)
    (hA : A0 z y ≤ a) (hB : b ≤ B0 z y)
    (hc : legA z * k z - y ≤ c) (hc0 : 0 ≤ c)
    (h : c*a < 2*z*y*b) : 0 < F z y := by
  have hA0 := A0_pos hz (by linarith only [hz']) y
  have hB0 := B0_pos hz hz' y
  have h1 : 2*z*y*b ≤ 2*z*y*B0 z y :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have h2 : (legA z*k z-y)*A0 z y ≤ c*a := by
    calc
      _ ≤ c*A0 z y := mul_le_mul_of_nonneg_right hc hA0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hA hc0
  unfold F
  rw [div_add_div _ _ hA0.ne' hB0.ne']
  apply div_pos _ (mul_pos hA0 hB0)
  linarith only [h1, h2, h]

private theorem leftLo : F (2377/10000) (280139/1000000) < 0 := by
  have hz : (0:ℝ) < 2377/10000 := by norm_num
  have hz' : (2377/10000:ℝ) < 3/4 := by norm_num
  have ha := legA_sq (show (2377/10000:ℝ) ≤ 1 by norm_num)
  have ha0 : 0 ≤ legA (2377/10000) := Real.sqrt_nonneg _
  have hal : (873097932651/1000000000000:ℝ) ≤ legA (2377/10000) := by nlinarith only [ha, ha0]
  have hau : legA (2377/10000) ≤ (873097932652/1000000000000:ℝ) := by nlinarith only [ha, ha0]
  have hs := scalar_squares hz.le (by linarith only [hz']) (280139/1000000)
  have hA0 := (A0_pos hz (by linarith only [hz']) (280139/1000000)).le
  have hB0 := (B0_pos hz hz' (280139/1000000)).le
  apply F_neg_box hz hz' (a := 18643583/100000000) (b := 51986908/100000000)
    (c := 37136306/100000000)
  all_goals try norm_num
  all_goals nlinarith only [ha, hal, hau, hs.1, hs.2.1, hs.2.2, hA0, hB0]

private theorem leftHi : F (2377/10000) (280141/1000000) > 0 := by
  have hz : (0:ℝ) < 2377/10000 := by norm_num
  have hz' : (2377/10000:ℝ) < 3/4 := by norm_num
  have ha := legA_sq (show (2377/10000:ℝ) ≤ 1 by norm_num)
  have ha0 : 0 ≤ legA (2377/10000) := Real.sqrt_nonneg _
  have hal : (873097932651/1000000000000:ℝ) ≤ legA (2377/10000) := by nlinarith only [ha, ha0]
  have hau : legA (2377/10000) ≤ (873097932652/1000000000000:ℝ) := by nlinarith only [ha, ha0]
  have hs := scalar_squares hz.le (by linarith only [hz']) (280141/1000000)
  have hA0 := (A0_pos hz (by linarith only [hz']) (280141/1000000)).le
  have hB0 := (B0_pos hz hz' (280141/1000000)).le
  apply F_pos_box hz hz' (a := 18643656/100000000) (b := 51986764/100000000)
    (c := 37136107/100000000)
  all_goals try norm_num
  all_goals nlinarith only [ha, hal, hau, hs.1, hs.2.1, hs.2.2, hA0, hB0]

private theorem rightLo : F (119/500) (279822/1000000) < 0 := by
  have hz : (0:ℝ) < 119/500 := by norm_num
  have hz' : (119/500:ℝ) < 3/4 := by norm_num
  have ha := legA_sq (show (119/500:ℝ) ≤ 1 by norm_num)
  have ha0 : 0 ≤ legA (119/500) := Real.sqrt_nonneg _
  have hal : (872926113711/1000000000000:ℝ) ≤ legA (119/500) := by nlinarith only [ha, ha0]
  have hau : legA (119/500) ≤ (872926113712/1000000000000:ℝ) := by nlinarith only [ha, ha0]
  have hs := scalar_squares hz.le (by linarith only [hz']) (279822/1000000)
  have hA0 := (A0_pos hz (by linarith only [hz']) (279822/1000000)).le
  have hB0 := (B0_pos hz hz' (279822/1000000)).le
  apply F_neg_box hz hz' (a := 18650269/100000000) (b := 51983296/100000000)
    (c := 37125188/100000000)
  all_goals try norm_num
  all_goals nlinarith only [ha, hal, hau, hs.1, hs.2.1, hs.2.2, hA0, hB0]

private theorem rightHi : F (119/500) (279824/1000000) > 0 := by
  have hz : (0:ℝ) < 119/500 := by norm_num
  have hz' : (119/500:ℝ) < 3/4 := by norm_num
  have ha := legA_sq (show (119/500:ℝ) ≤ 1 by norm_num)
  have ha0 : 0 ≤ legA (119/500) := Real.sqrt_nonneg _
  have hal : (872926113711/1000000000000:ℝ) ≤ legA (119/500) := by nlinarith only [ha, ha0]
  have hau : legA (119/500) ≤ (872926113712/1000000000000:ℝ) := by nlinarith only [ha, ha0]
  have hs := scalar_squares hz.le (by linarith only [hz']) (279824/1000000)
  have hA0 := (A0_pos hz (by linarith only [hz']) (279824/1000000)).le
  have hB0 := (B0_pos hz hz' (279824/1000000)).le
  apply F_pos_box hz hz' (a := 18650342/100000000) (b := 51983152/100000000)
    (c := 37124989/100000000)
  all_goals try norm_num
  all_goals nlinarith only [ha, hal, hau, hs.1, hs.2.1, hs.2.2, hA0, hB0]

theorem left_y : yRoot (2377/10000) ∈ Icc (280139/1000000 : ℝ) (280141/1000000) := by
  have h := F_strictMono (z := 2377/10000) (by norm_num) (by norm_num)
  have he := (yRoot_spec (z := 2377/10000) (by norm_num) (by norm_num)).2
  exact ⟨h.le_iff_le.mp (by rw [he]; exact leftLo.le),
    h.le_iff_le.mp (by rw [he]; exact leftHi.le)⟩

theorem right_y : yRoot (119/500) ∈ Icc (279822/1000000 : ℝ) (279824/1000000) := by
  have h := F_strictMono (z := 119/500) (by norm_num) (by norm_num)
  have he := (yRoot_spec (z := 119/500) (by norm_num) (by norm_num)).2
  exact ⟨h.le_iff_le.mp (by rw [he]; exact rightLo.le),
    h.le_iff_le.mp (by rw [he]; exact rightHi.le)⟩

private theorem left_length_box {y : ℝ} (hy : y ∈ Icc (280139/1000000 : ℝ) (280141/1000000)) :
    (186435/1000000:ℝ) ≤ A0 (2377/10000) y ∧ (519867/1000000:ℝ) ≤ B0 (2377/10000) y := by
  have hz : (0:ℝ) ≤ 2377/10000 := by norm_num
  have ha := legA_sq (show (2377/10000:ℝ) ≤ 1 by norm_num)
  have ha0 : 0 ≤ legA (2377/10000) := Real.sqrt_nonneg _
  have hal : (873097932651/1000000000000:ℝ) ≤ legA (2377/10000) := by nlinarith only [ha, ha0]
  have hau : legA (2377/10000) ≤ (873097932652/1000000000000:ℝ) := by nlinarith only [ha, ha0]
  have hs := scalar_squares hz (by norm_num) y
  have hd : (3713610/10000000:ℝ) ≤ 2*(1-(2377/10000:ℝ))-legA (2377/10000)-y := by linarith only [hau, hy.2]
  have hd' : 2*(1-(2377/10000:ℝ))-legA (2377/10000)-y ≤ (3713631/10000000:ℝ) := by linarith only [hal, hy.1]
  have hd2 := (sq_le_sq₀ (show (0:ℝ) ≤ 3713610/10000000 by norm_num)
    (by linarith only [hd] : 0 ≤ 2*(1-(2377/10000:ℝ))-legA (2377/10000)-y)).mpr hd
  have hd2' := (sq_le_sq₀ (by linarith only [hd] : 0 ≤ 2*(1-(2377/10000:ℝ))-legA (2377/10000)-y)
    (show (0:ℝ) ≤ 3713631/10000000 by norm_num)).mpr hd'
  have hy2 := (sq_le_sq₀ (show (0:ℝ) ≤ 280139/1000000 by norm_num)
    (by linarith only [hy.1] : 0 ≤ y)).mpr hy.1
  have hy2' := (sq_le_sq₀ (by linarith only [hy.1] : 0 ≤ y)
    (show (0:ℝ) ≤ 280141/1000000 by norm_num)).mpr hy.2
  have hA0 := (A0_pos (show (0:ℝ) < 2377/10000 by norm_num) (by norm_num) y).le
  have hB0 := (B0_pos (show (0:ℝ) < 2377/10000 by norm_num) (by norm_num) y).le
  -- Rewrite the square of the negative displacement.
  have he : (y-(2*(1-(2377/10000:ℝ))-legA (2377/10000)))^2 =
      (2*(1-(2377/10000:ℝ))-legA (2377/10000)-y)^2 := by ring
  rw [he] at hs
  constructor <;> nlinarith only [hs.2.1, hs.2.2, hal, hau, hd2, hd2', hy2, hy2', hA0, hB0]

private theorem right_length_box {y : ℝ} (hy : y ∈ Icc (279822/1000000 : ℝ) (279824/1000000)) :
    A0 (119/500) y ≤ (186504/1000000:ℝ) ∧ B0 (119/500) y ≤ (519834/1000000:ℝ) := by
  have hz : (0:ℝ) ≤ 119/500 := by norm_num
  have ha := legA_sq (show (119/500:ℝ) ≤ 1 by norm_num)
  have ha0 : 0 ≤ legA (119/500) := Real.sqrt_nonneg _
  have hal : (872926113711/1000000000000:ℝ) ≤ legA (119/500) := by nlinarith only [ha, ha0]
  have hau : legA (119/500) ≤ (872926113712/1000000000000:ℝ) := by nlinarith only [ha, ha0]
  have hs := scalar_squares hz (by norm_num) y
  have hd : (3712498/10000000:ℝ) ≤ 2*(1-(119/500:ℝ))-legA (119/500)-y := by linarith only [hau, hy.2]
  have hd' : 2*(1-(119/500:ℝ))-legA (119/500)-y ≤ (3712519/10000000:ℝ) := by linarith only [hal, hy.1]
  have hd2 := (sq_le_sq₀ (show (0:ℝ) ≤ 3712498/10000000 by norm_num)
    (by linarith only [hd] : 0 ≤ 2*(1-(119/500:ℝ))-legA (119/500)-y)).mpr hd
  have hd2' := (sq_le_sq₀ (by linarith only [hd] : 0 ≤ 2*(1-(119/500:ℝ))-legA (119/500)-y)
    (show (0:ℝ) ≤ 3712519/10000000 by norm_num)).mpr hd'
  have hy2 := (sq_le_sq₀ (show (0:ℝ) ≤ 279822/1000000 by norm_num)
    (by linarith only [hy.1] : 0 ≤ y)).mpr hy.1
  have hy2' := (sq_le_sq₀ (by linarith only [hy.1] : 0 ≤ y)
    (show (0:ℝ) ≤ 279824/1000000 by norm_num)).mpr hy.2
  have hA0 := (A0_pos (show (0:ℝ) < 119/500 by norm_num) (by norm_num) y).le
  have hB0 := (B0_pos (show (0:ℝ) < 119/500 by norm_num) (by norm_num) y).le
  -- Rewrite the square of the negative displacement.
  have he : (y-(2*(1-(119/500:ℝ))-legA (119/500)))^2 =
      (2*(1-(119/500:ℝ))-legA (119/500)-y)^2 := by ring
  rw [he] at hs
  constructor <;> nlinarith only [hs.2.1, hs.2.2, hal, hau, hd2, hd2', hy2, hy2', hA0, hB0]

theorem totalLength_left_bound : (89273/100000:ℝ) < totalLength (2377/10000) := by
  obtain ⟨ha,hb⟩ := left_length_box left_y
  unfold totalLength
  linarith only [ha,hb]

theorem totalLength_right_bound : totalLength (119/500) < (8929/10000:ℝ) := by
  obtain ⟨ha,hb⟩ := right_length_box right_y
  unfold totalLength
  linarith only [ha,hb]

end Bellman.RightPilot.Arc25
