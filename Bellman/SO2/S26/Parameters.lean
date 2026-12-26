import Bellman.SO2.Model
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination

/-!
# S26 scalar parameters, unique root, and 30-degree endpoint values

Direct translation of the S26 scalar system (`atlas_2026_11_02/upper_manual.md`
and `SO2_Case_Verification.md`):
  d(z) = 1 - a, k(z) = 2a - 1,
  A₀(z, y) = √(z y² + d²), B₀(z, y) = √((y - a k)² + z k²),
  F(z, y) = 2 z y / A₀ + (y - a k) / B₀.
Proves strict monotonicity and existence/uniqueness of `yRoot z ∈ (0, a k)` for
`0 < z < 3 / 4`, the explicit bracket `yRoot z ∈ [1 / 4, 3 / 8]` on `[1 / 5, 1 / 4]`,
and exact radical evaluation at `z = 1 / 4`.
-/

namespace Bellman.SO2.S26

noncomputable def d (z : ℝ) : ℝ := 1 - legA z
noncomputable def k (z : ℝ) : ℝ := 2 * legA z - 1

noncomputable def A0 (z y : ℝ) : ℝ := Real.sqrt (z * y ^ 2 + d z ^ 2)
noncomputable def B0 (z y : ℝ) : ℝ := Real.sqrt ((y - legA z * k z) ^ 2 + z * k z ^ 2)

noncomputable def F (z y : ℝ) : ℝ :=
  2 * z * y / A0 z y + (y - legA z * k z) / B0 z y

theorem legA_gt_half {z : ℝ} (hz1 : z < 3 / 4) : 1 / 2 < legA z := by
  have ha0 : 0 ≤ legA z := Real.sqrt_nonneg _
  have h : (1 / 2 : ℝ) ^ 2 < legA z ^ 2 := by
    rw [legA_sq (by linarith only [hz1])]
    linarith only [hz1]
  nlinarith only [h, ha0]

theorem legA_lt_one {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) : legA z < 1 := by
  have ha0 : 0 ≤ legA z := Real.sqrt_nonneg _
  have h : legA z ^ 2 < 1 ^ 2 := by rw [legA_sq hz1]; linarith only [hz0]
  nlinarith only [h, ha0]

theorem d_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) : 0 < d z := by
  unfold d
  linarith only [legA_lt_one hz0 hz1]

theorem k_pos {z : ℝ} (hz1 : z < 3 / 4) : 0 < k z := by
  unfold k
  linarith only [legA_gt_half hz1]

theorem A0_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) (y : ℝ) : 0 < A0 z y := by
  unfold A0
  refine Real.sqrt_pos.2 ?_
  have hd : 0 < d z ^ 2 := sq_pos_of_pos (d_pos hz0 hz1)
  have hy : 0 ≤ z * y ^ 2 := mul_nonneg hz0.le (sq_nonneg y)
  linarith only [hd, hy]

theorem B0_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (y : ℝ) : 0 < B0 z y := by
  unfold B0
  refine Real.sqrt_pos.2 ?_
  have hk : 0 < z * k z ^ 2 := mul_pos hz0 (sq_pos_of_pos (k_pos hz1))
  have hy : 0 ≤ (y - legA z * k z) ^ 2 := sq_nonneg _
  linarith only [hk, hy]

theorem A0_sq {z : ℝ} (hz0 : 0 ≤ z) (y : ℝ) :
    A0 z y ^ 2 = z * y ^ 2 + d z ^ 2 := by
  unfold A0
  exact Real.sq_sqrt (by positivity)

theorem B0_sq {z : ℝ} (hz0 : 0 ≤ z) (y : ℝ) :
    B0 z y ^ 2 = (y - legA z * k z) ^ 2 + z * k z ^ 2 := by
  unfold B0
  exact Real.sq_sqrt (by positivity)

private theorem strictMono_div_sqrt {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    StrictMono (fun t : ℝ => t / Real.sqrt (c * t ^ 2 + p)) := by
  intro x y hxy
  have hx0 : 0 < Real.sqrt (c * x ^ 2 + p) := Real.sqrt_pos.2 (by positivity)
  have hy0 : 0 < Real.sqrt (c * y ^ 2 + p) := Real.sqrt_pos.2 (by positivity)
  have hsq : ∀ t : ℝ, Real.sqrt (c * t ^ 2 + p) ^ 2 = c * t ^ 2 + p :=
    fun t => Real.sq_sqrt (by positivity)
  rcases le_or_gt 0 x with hx | hx
  · have hy : 0 < y := hx.trans_lt hxy
    rw [div_lt_div_iff₀ hx0 hy0]
    apply (sq_lt_sq₀ (mul_nonneg hx hy0.le) (mul_nonneg hy.le hx0.le)).mp
    rw [mul_pow, mul_pow, hsq x, hsq y]
    have hdiff : y ^ 2 * (c * x ^ 2 + p) - x ^ 2 * (c * y ^ 2 + p) =
        p * (y - x) * (y + x) := by ring
    have hpos : 0 < p * (y - x) * (y + x) := by
      have : 0 < y - x := sub_pos.mpr hxy
      have : 0 < y + x := by linarith only [hx, hy]
      positivity
    linarith only [hdiff, hpos]
  · rcases le_or_gt 0 y with hy | hy
    · have h1 : x / Real.sqrt (c * x ^ 2 + p) < 0 := div_neg_of_neg_of_pos hx hx0
      have h2 : 0 ≤ y / Real.sqrt (c * y ^ 2 + p) := div_nonneg hy hy0.le
      linarith only [h1, h2]
    · rw [div_lt_div_iff₀ hx0 hy0]
      have hlhs : x * Real.sqrt (c * y ^ 2 + p) = -((-x) * Real.sqrt (c * y ^ 2 + p)) := by ring
      have hrhs : y * Real.sqrt (c * x ^ 2 + p) = -((-y) * Real.sqrt (c * x ^ 2 + p)) := by ring
      rw [hlhs, hrhs, neg_lt_neg_iff]
      apply (sq_lt_sq₀ (mul_nonneg (by linarith only [hy]) hx0.le)
        (mul_nonneg (by linarith only [hx]) hy0.le)).mp
      rw [mul_pow, mul_pow, hsq x, hsq y]
      have hdiff : (-x) ^ 2 * (c * y ^ 2 + p) - (-y) ^ 2 * (c * x ^ 2 + p) =
          p * (y - x) * (-x - y) := by ring
      have hpos : 0 < p * (y - x) * (-x - y) := by
        have : 0 < y - x := sub_pos.mpr hxy
        have : 0 < -x - y := by linarith only [hx, hy]
        positivity
      linarith only [hdiff, hpos]

theorem F_strictMono {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) : StrictMono (F z) := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  have h1 : StrictMono (fun y : ℝ => 2 * z * (y / A0 z y)) := by
    have hm := strictMono_div_sqrt hz0 (sq_pos_of_pos (d_pos hz0 hzle))
    exact hm.const_mul (by positivity)
  have h2 : StrictMono (fun y : ℝ => (y - legA z * k z) / B0 z y) := by
    have hm := strictMono_div_sqrt one_pos (mul_pos hz0 (sq_pos_of_pos (k_pos hz1)))
    intro x y hxy
    simpa only [B0, one_mul] using hm (sub_lt_sub_right hxy (legA z * k z))
  intro x y hxy
  unfold F
  exact add_lt_add (by simpa only [mul_div_assoc] using h1 hxy) (h2 hxy)

theorem F_continuous {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) : Continuous (F z) := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  unfold F
  refine Continuous.add ?_ ?_
  · exact (continuous_const.mul continuous_id).div (by unfold A0; fun_prop)
      (fun y => (A0_pos hz0 hzle y).ne')
  · exact (continuous_id.sub continuous_const).div (by unfold B0; fun_prop)
      (fun y => (B0_pos hz0 hz1 y).ne')

theorem F_zero_neg {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) : F z 0 < 0 := by
  have ha : 0 < legA z := legA_pos (by linarith only [hz1])
  have hk : 0 < k z := k_pos hz1
  have hb : 0 < B0 z 0 := B0_pos hz0 hz1 0
  unfold F
  rw [mul_zero, zero_div, zero_add, zero_sub, neg_div, Left.neg_neg_iff]
  exact div_pos (mul_pos ha hk) hb

theorem F_ak_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) : 0 < F z (legA z * k z) := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  have ha : 0 < legA z := legA_pos (by linarith only [hz1])
  have hk : 0 < k z := k_pos hz1
  have hA : 0 < A0 z (legA z * k z) := A0_pos hz0 hzle _
  unfold F
  rw [sub_self, zero_div, add_zero]
  exact div_pos (mul_pos (mul_pos (by norm_num) hz0) (mul_pos ha hk)) hA

theorem root_existsUnique {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) :
    ∃! y : ℝ, y ∈ Set.Icc 0 (legA z * k z) ∧ F z y = 0 := by
  have hak : 0 ≤ legA z * k z := mul_nonneg (legA_pos (by linarith only [hz1])).le (k_pos hz1).le
  have hzero : (0 : ℝ) ∈ Set.Icc (F z 0) (F z (legA z * k z)) :=
    ⟨(F_zero_neg hz0 hz1).le, (F_ak_pos hz0 hz1).le⟩
  obtain ⟨y, hy, hFy⟩ := intermediate_value_Icc hak (F_continuous hz0 hz1).continuousOn hzero
  refine ⟨y, ⟨hy, hFy⟩, ?_⟩
  intro y' hy'
  exact (F_strictMono hz0 hz1).injective (hy'.2.trans hFy.symm)

noncomputable def yRoot (z : ℝ) : ℝ :=
  if h : 0 < z ∧ z < 3 / 4 then
    Classical.choose (ExistsUnique.exists (root_existsUnique h.1 h.2))
  else 0

theorem yRoot_spec {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) :
    yRoot z ∈ Set.Icc 0 (legA z * k z) ∧ F z (yRoot z) = 0 := by
  have h : 0 < z ∧ z < 3 / 4 := ⟨hz0, hz1⟩
  simpa only [yRoot, dif_pos h] using
    Classical.choose_spec (ExistsUnique.exists (root_existsUnique h.1 h.2))

theorem yRoot_mem_Ioo {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) :
    yRoot z ∈ Set.Ioo 0 (legA z * k z) := by
  have hs := yRoot_spec hz0 hz1
  refine ⟨lt_of_le_of_ne hs.1.1 ?_, lt_of_le_of_ne hs.1.2 ?_⟩
  · intro h0
    exact (F_zero_neg hz0 hz1).ne (h0 ▸ hs.2)
  · intro h1
    exact (F_ak_pos hz0 hz1).ne' (h1 ▸ hs.2)

theorem eq_yRoot_of_F_eq_zero {z y : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4)
    (hF : F z y = 0) : y = yRoot z :=
  (F_strictMono hz0 hz1).injective (hF.trans (yRoot_spec hz0 hz1).2.symm)

theorem legA_mem_slab {z : ℝ} (hz0 : 1 / 5 ≤ z) (hz1 : z ≤ 1 / 4) :
    legA z ∈ Set.Icc (173 / 200 : ℝ) (179 / 200) := by
  have ha0 : 0 ≤ legA z := Real.sqrt_nonneg _
  have ha2 : legA z ^ 2 = 1 - z := legA_sq (by linarith only [hz1])
  constructor
  · have h : (173 / 200 : ℝ) ^ 2 ≤ legA z ^ 2 := by rw [ha2]; norm_num at *; linarith only [hz1]
    nlinarith only [ha0, h]
  · have h : legA z ^ 2 ≤ (179 / 200 : ℝ) ^ 2 := by rw [ha2]; norm_num at *; linarith only [hz0]
    nlinarith only [ha0, h]

private theorem ak_gt_three_eighths {z : ℝ} (hz0 : 1 / 5 ≤ z) (hz1 : z ≤ 1 / 4) :
    (3 / 8 : ℝ) < legA z * k z := by
  have ha := (legA_mem_slab hz0 hz1).1
  unfold k
  nlinarith only [ha]

theorem F_quarter_neg {z : ℝ} (hz0 : 1 / 5 ≤ z) (hz1 : z ≤ 1 / 4) :
    F z (1 / 4) < 0 := by
  have hzpos : 0 < z := by linarith only [hz0]
  have hzlt : z < 3 / 4 := by linarith only [hz1]
  have hzle : z ≤ 1 := by linarith only [hz1]
  have hA : 0 < A0 z (1 / 4) := A0_pos hzpos hzle _
  have hB : 0 < B0 z (1 / 4) := B0_pos hzpos hzlt _
  have hak : (1 / 4 : ℝ) < legA z * k z := by linarith only [ak_gt_three_eighths hz0 hz1]
  unfold F
  rw [div_add_div _ _ hA.ne' hB.ne']
  refine div_neg_of_neg_of_pos ?_ (mul_pos hA hB)
  have h1 : 0 < 2 * z * (1 / 4) * B0 z (1 / 4) := by positivity
  have h2 : 0 < (legA z * k z - 1 / 4) * A0 z (1 / 4) :=
    mul_pos (sub_pos.mpr hak) hA
  suffices hsq : (2 * z * (1 / 4) * B0 z (1 / 4)) ^ 2 <
      ((legA z * k z - 1 / 4) * A0 z (1 / 4)) ^ 2 by
    have hlt : 2 * z * (1 / 4) * B0 z (1 / 4) < (legA z * k z - 1 / 4) * A0 z (1 / 4) := by
      nlinarith only [hsq, h1, h2]
    linarith only [hlt]
  simp only [mul_pow, A0_sq hzpos.le, B0_sq hzpos.le]
  have ha := legA_sq hzle
  have hmem := legA_mem_slab hz0 hz1
  unfold d k
  set a := legA z
  let u := a - 173 / 200
  let v := 179 / 200 - a
  have hu : 0 ≤ u := sub_nonneg.mpr hmem.1
  have hv : 0 ≤ v := sub_nonneg.mpr hmem.2
  have huv : u + v = 3 / 100 := by dsimp [u, v]; ring
  have hsub :
      (3 / 100 : ℝ) ^ 6 * (((a * (2 * a - 1) - 1 / 4) ^ 2 * (z * (1 / 4) ^ 2 + (1 - a) ^ 2)) -
        ((2 * z * (1 / 4)) ^ 2 * ((1 / 4 - a * (2 * a - 1)) ^ 2 + z * (2 * a - 1) ^ 2))) =
      (32592683367/64000000000000) * u^0 * v^6 +
      (69453896499/16000000000000) * u^1 * v^5 +
      (178085675979/12800000000000) * u^2 * v^4 +
      (8956072233/400000000000) * u^3 * v^3 +
      (249123245841/12800000000000) * u^4 * v^2 +
      (140129194509/16000000000000) * u^5 * v^1 +
      (102666768813/64000000000000) * u^6 * v^0 := by
    have hz_eq : z = 1 - a ^ 2 := by linarith only [ha]
    rw [hz_eq]
    dsimp [u, v]
    ring
  have hpos_rhs : 0 < (3 / 100 : ℝ) ^ 6 *
      (((a * (2 * a - 1) - 1 / 4) ^ 2 * (z * (1 / 4) ^ 2 + (1 - a) ^ 2)) -
        ((2 * z * (1 / 4)) ^ 2 * ((1 / 4 - a * (2 * a - 1)) ^ 2 + z * (2 * a - 1) ^ 2))) := by
    rw [hsub]
    rcases eq_or_lt_of_le hu with hu0 | hu'
    · rw [← hu0, zero_add] at huv
      rw [← hu0]
      positivity
    · positivity
  nlinarith only [hpos_rhs]

theorem F_three_eighths_pos {z : ℝ} (hz0 : 1 / 5 ≤ z) (hz1 : z ≤ 1 / 4) :
    0 < F z (3 / 8) := by
  have hzpos : 0 < z := by linarith only [hz0]
  have hzlt : z < 3 / 4 := by linarith only [hz1]
  have hzle : z ≤ 1 := by linarith only [hz1]
  have hA : 0 < A0 z (3 / 8) := A0_pos hzpos hzle _
  have hB : 0 < B0 z (3 / 8) := B0_pos hzpos hzlt _
  have hak : (3 / 8 : ℝ) < legA z * k z := ak_gt_three_eighths hz0 hz1
  unfold F
  rw [div_add_div _ _ hA.ne' hB.ne']
  refine div_pos ?_ (mul_pos hA hB)
  have h1 : 0 < 2 * z * (3 / 8) * B0 z (3 / 8) := by positivity
  have h2 : 0 < (legA z * k z - 3 / 8) * A0 z (3 / 8) :=
    mul_pos (sub_pos.mpr hak) hA
  suffices hsq : ((legA z * k z - 3 / 8) * A0 z (3 / 8)) ^ 2 <
      (2 * z * (3 / 8) * B0 z (3 / 8)) ^ 2 by
    have hlt : (legA z * k z - 3 / 8) * A0 z (3 / 8) < 2 * z * (3 / 8) * B0 z (3 / 8) := by
      nlinarith only [hsq, h1, h2]
    linarith only [hlt]
  simp only [mul_pow, A0_sq hzpos.le, B0_sq hzpos.le]
  have ha := legA_sq hzle
  have hmem := legA_mem_slab hz0 hz1
  unfold d k
  set a := legA z
  let u := a - 173 / 200
  let v := 179 / 200 - a
  have hu : 0 ≤ u := sub_nonneg.mpr hmem.1
  have hv : 0 ≤ v := sub_nonneg.mpr hmem.2
  have huv : u + v = 3 / 100 := by dsimp [u, v]; ring
  have hsub :
      (3 / 100 : ℝ) ^ 6 * (((2 * z * (3 / 8)) ^ 2 * ((3 / 8 - a * (2 * a - 1)) ^ 2 + z * (2 * a - 1) ^ 2)) -
        ((a * (2 * a - 1) - 3 / 8) ^ 2 * (z * (3 / 8) ^ 2 + (1 - a) ^ 2))) =
      (1475420244993/409600000000000) * u^0 * v^6 +
      (3851474952717/204800000000000) * u^1 * v^5 +
      (3280661507691/81920000000000) * u^2 * v^4 +
      (906094279431/20480000000000) * u^3 * v^3 +
      (2169097284339/81920000000000) * u^4 * v^2 +
      (1638154444797/204800000000000) * u^5 * v^1 +
      (376929571977/409600000000000) * u^6 * v^0 := by
    have hz_eq : z = 1 - a ^ 2 := by linarith only [ha]
    rw [hz_eq]
    dsimp [u, v]
    ring
  have hpos_rhs : 0 < (3 / 100 : ℝ) ^ 6 *
      (((2 * z * (3 / 8)) ^ 2 * ((3 / 8 - a * (2 * a - 1)) ^ 2 + z * (2 * a - 1) ^ 2)) -
        ((a * (2 * a - 1) - 3 / 8) ^ 2 * (z * (3 / 8) ^ 2 + (1 - a) ^ 2))) := by
    rw [hsub]
    rcases eq_or_lt_of_le hu with hu0 | hu'
    · rw [← hu0, zero_add] at huv
      rw [← hu0]
      positivity
    · positivity
  nlinarith only [hpos_rhs]

theorem yRoot_mem_slab {z : ℝ} (hz0 : 1 / 5 ≤ z) (hz1 : z ≤ 1 / 4) :
    yRoot z ∈ Set.Icc (1 / 4 : ℝ) (3 / 8) := by
  have hzpos : 0 < z := by linarith only [hz0]
  have hzlt : z < 3 / 4 := by linarith only [hz1]
  have hm := F_strictMono hzpos hzlt
  have hy := (yRoot_spec hzpos hzlt).2
  constructor
  · exact (hm.le_iff_le.mp (by rw [hy]; exact (F_quarter_neg hz0 hz1).le))
  · exact (hm.le_iff_le.mp (by rw [hy]; exact (F_three_eighths_pos hz0 hz1).le))

private theorem sqrt4_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem legA_quarter : legA (1 / 4) = Real.sqrt 3 / 2 := by
  unfold legA
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num), sqrt4_eq_two]

theorem legB_quarter : legB (1 / 4) = 1 / 2 := by
  unfold legB
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one, sqrt4_eq_two]

private theorem sqrt3_lt_two : Real.sqrt 3 < 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

private theorem sqrt2_lt_sqrt6 : Real.sqrt 2 < Real.sqrt 6 :=
  Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem sqrt6_le_two_sqrt2 : Real.sqrt 6 < 2 * Real.sqrt 2 := by
  have h1 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 6, Real.sqrt_nonneg 2]

theorem A0_quarter :
    A0 (1 / 4) (2 - Real.sqrt 3) = Real.sqrt 2 - Real.sqrt 6 / 2 := by
  have hpos : 0 ≤ Real.sqrt 2 - Real.sqrt 6 / 2 := by linarith only [sqrt6_le_two_sqrt2]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hpos).mp
  change Real.sqrt (1 / 4 * (2 - Real.sqrt 3) ^ 2 + d (1 / 4) ^ 2) ^ 2 = _
  rw [Real.sq_sqrt (by positivity)]
  unfold d
  rw [legA_quarter]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  nlinarith only [hs3, hs2, hs6, h23]

theorem B0_quarter :
    B0 (1 / 4) (2 - Real.sqrt 3) = (Real.sqrt 6 - Real.sqrt 2) / 2 := by
  have hpos : 0 ≤ (Real.sqrt 6 - Real.sqrt 2) / 2 := by linarith only [sqrt2_lt_sqrt6]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hpos).mp
  change Real.sqrt ((2 - Real.sqrt 3 - legA (1 / 4) * k (1 / 4)) ^ 2 + 1 / 4 * k (1 / 4) ^ 2) ^ 2 = _
  rw [Real.sq_sqrt (by positivity)]
  unfold k
  rw [legA_quarter]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  nlinarith only [hs3, hs2, hs6, h23]

theorem yRoot_quarter : yRoot (1 / 4) = 2 - Real.sqrt 3 := by
  symm
  apply eq_yRoot_of_F_eq_zero (by norm_num) (by norm_num)
  unfold F
  rw [A0_quarter, B0_quarter]
  unfold k
  rw [legA_quarter]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h32 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h36 : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (3 : ℝ) * 6 = 3 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hA : Real.sqrt 2 - Real.sqrt 6 / 2 ≠ 0 := by linarith only [sqrt6_le_two_sqrt2]
  have hB : (Real.sqrt 6 - Real.sqrt 2) / 2 ≠ 0 := by linarith only [sqrt2_lt_sqrt6]
  rw [div_add_div _ _ hA hB, div_eq_zero_iff]
  left
  linear_combination (-(Real.sqrt 2 - Real.sqrt 6 / 2) / 2) * hs3 + (-1 / 4 : ℝ) * h32

theorem length_at_quarter :
    2 * A0 (1 / 4) (yRoot (1 / 4)) + B0 (1 / 4) (yRoot (1 / 4)) =
      (3 * Real.sqrt 2 - Real.sqrt 6) / 2 := by
  rw [yRoot_quarter, A0_quarter, B0_quarter]
  ring

end Bellman.SO2.S26
