import Bellman.SO2.S26.ZPath
import Bellman.SO2.S27.EndpointForce
import Bellman.SO2.S27.EndpointOrderData

/-!
# S26 four-forest matching calibration and analytic template-mask bounds

Direct translation of `internal_below30_z_global_2026-10-14.md` §§4–5 and
`below30_z_exact_audit.py`:
1. Defines the continuous 4-forest matching calibration `(lam1, lam2, nu, eta)`,
   unit vectors `uVec`, `wVecCalib`, `n0Vec`, and `residual`.
2. Proves the exact raw algebraic force balance
   `b • (uVec - wVecCalib - nu • n0Vec - eta • N) = F • N`,
   mass identity `a * b * (lam1 + lam2 + 2 * nu) = 2 * A0 + B0 - y * F`, and
   residual norm identity `‖uVec - nu • n0Vec‖^2 = 1 + eta * residual` at `y = yRoot z`.
3. Proves the quadratic barrier theorem `residual z (yRoot z) ≤ 0` for all
   `z ∈ [121/500, 1/4]`.
4. Connects the 5 analytic masks `297, 4905, 1212416, 809, 3309568` of
   `S27.EndpointOrder.exactMasks` to `S27.prefixForce`, proving `‖prefixForce ...‖ ≤ 1`.
-/

namespace Bellman.SO2.S26

open Set

noncomputable def uVec (z y : ℝ) : ℂ := (A0 z y)⁻¹ • vertexV z y
noncomputable def wVecCalib (z y : ℝ) : ℂ := (B0 z y)⁻¹ • middleStep z y
noncomputable def n0Vec (z : ℝ) : ℂ := ⟨2 * legA z * legB z, 1 - 2 * z⟩

noncomputable def nu (z y : ℝ) : ℝ :=
  ((k z - legA z * y) / B0 z y - d z / A0 z y) / legB z

noncomputable def eta (z y : ℝ) : ℝ :=
  (legA z * d z - z * y) / (legB z * A0 z y)

noncomputable def lam2 (z y : ℝ) : ℝ :=
  eta z y - legA z * nu z y

noncomputable def lam1 (z y : ℝ) : ℝ :=
  ((legA z * legB z * y + legB z * d z) / A0 z y - z * nu z y) / legA z

noncomputable def residual (z y : ℝ) : ℝ :=
  (3 * z * y + legA z * d z) / (legB z * A0 z y) +
    2 * legA z * (legA z * y - k z) / (legB z * B0 z y)

noncomputable def s26Mass (z : ℝ) : ℝ :=
  totalLength z / (legA z * legB z)

noncomputable def wCalib (z : ℝ) (f : Fin 10) : ℝ :=
  (![lam1 z (yRoot z), lam2 z (yRoot z), nu z (yRoot z), nu z (yRoot z),
     0, 0, 0, 0, 0, 0] : Fin 10 → ℝ) f

noncomputable def splitCalib (z : ℝ) : ℝ :=
  eta z (yRoot z)

theorem norm_uVec {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) (y : ℝ) :
    ‖uVec z y‖ = 1 := by
  have hA : 0 < A0 z y := A0_pos hz0 hz1 y
  rw [uVec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hA.le),
    norm_vertexV hz0.le hz1 y, inv_mul_cancel₀ hA.ne']

theorem norm_wVecCalib {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (y : ℝ) :
    ‖wVecCalib z y‖ = 1 := by
  have hB : 0 < B0 z y := B0_pos hz0 hz1 y
  rw [wVecCalib, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hB.le),
    norm_middleStep hz0.le (by linarith only [hz1]) y, inv_mul_cancel₀ hB.ne']

theorem norm_n0Vec {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ‖n0Vec z‖ = 1 := by
  have hsq : ‖n0Vec z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (2 * legA z * legB z) * (2 * legA z * legB z) + (1 - 2 * z) * (1 - 2 * z) = 1
    have ha := legA_sq hz1
    have hb := legB_sq hz0
    calc
      (2 * legA z * legB z) * (2 * legA z * legB z) + (1 - 2 * z) * (1 - 2 * z)
        = 4 * legA z ^ 2 * legB z ^ 2 + (1 - 2 * z) ^ 2 := by ring
      _ = 4 * (1 - z) * z + (1 - 2 * z) ^ 2 := by rw [ha, hb]
      _ = 1 := by ring
  nlinarith [norm_nonneg (n0Vec z)]

theorem dot_normal_n0Vec {z : ℝ} (hz0 : 0 ≤ z) :
    dot (normal (legA z) (legB z)) (n0Vec z) = legA z := by
  have hb := legB_sq hz0
  unfold dot normal n0Vec
  simp only
  calc
    legB z * (2 * legA z * legB z) + legA z * (1 - 2 * z)
      = legA z * (2 * legB z ^ 2 + (1 - 2 * z)) := by ring
    _ = legA z * (2 * z + (1 - 2 * z)) := by rw [hb]
    _ = legA z := by ring

theorem force_balance_raw {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (y : ℝ) :
    legB z • (uVec z y - wVecCalib z y - nu z y • n0Vec z - eta z y • normal (legA z) (legB z)) =
      F z y • normal (legA z) (legB z) := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  have hb0 : 0 < legB z := legB_pos hz0
  have hA0 : 0 < A0 z y := A0_pos hz0 hzle y
  have hB0 : 0 < B0 z y := B0_pos hz0 hz1 y
  have ha2 : legA z ^ 2 = 1 - z := legA_sq hzle
  have hb2 : legB z ^ 2 = z := legB_sq hz0.le
  have ha3 : legA z ^ 3 = (1 - z) * legA z := by rw [pow_succ, ha2]
  have hb3 : legB z ^ 3 = z * legB z := by rw [pow_succ, hb2]
  have hb4 : legB z ^ 4 = z ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hb2]
  apply Complex.ext
  · simp only [Complex.smul_re, Complex.sub_re, Complex.mul_re, smul_eq_mul,
      uVec, wVecCalib, n0Vec, normal, vertexV, middleStep, secondVertex, endpointD,
      nu, eta, F, d, k]
    field_simp [hb0.ne', hA0.ne', hB0.ne']
    ring_nf
    simp only [ha2, ha3, hb2, hb3, hb4]
    ring
  · simp only [Complex.smul_im, Complex.sub_im, Complex.mul_im, smul_eq_mul,
      uVec, wVecCalib, n0Vec, normal, vertexV, middleStep, secondVertex, endpointD,
      nu, eta, F, d, k]
    field_simp [hb0.ne', hA0.ne', hB0.ne']
    ring_nf
    simp only [ha2, ha3, hb2, hb3, hb4]
    ring

theorem raw_mass_identity {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (y : ℝ) :
    legA z * legB z * (lam1 z y + lam2 z y + 2 * nu z y) =
      2 * A0 z y + B0 z y - y * F z y := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  have ha0 : 0 < legA z := legA_pos (by linarith only [hz1])
  have hb0 : 0 < legB z := legB_pos hz0
  have hA0 : 0 < A0 z y := A0_pos hz0 hzle y
  have hB0 : 0 < B0 z y := B0_pos hz0 hz1 y
  have ha2 := legA_sq hzle
  have hb2 := legB_sq hz0.le
  have hAsq := A0_sq hz0.le y
  have hBsq := B0_sq hz0.le y
  have hA_inv : (z * y ^ 2 + d z ^ 2) / A0 z y = A0 z y := by
    rw [← hAsq, pow_two, mul_div_cancel_right₀ _ hA0.ne']
  have hB_inv : ((y - legA z * k z) ^ 2 + z * k z ^ 2) / B0 z y = B0 z y := by
    rw [← hBsq, pow_two, mul_div_cancel_right₀ _ hB0.ne']
  have hnu : legB z * nu z y = (k z - legA z * y) / B0 z y - d z / A0 z y := by
    unfold nu; exact mul_div_cancel₀ _ hb0.ne'
  have heta : legB z * eta z y = (legA z * d z - z * y) / A0 z y := by
    unfold eta; field_simp [hb0.ne']; ring
  have hstep : legA z * legB z * (lam1 z y + lam2 z y + 2 * nu z y) =
      2 * d z ^ 2 / A0 z y + k z * (k z - legA z * y) / B0 z y := by
    have hlam1 : legA z * lam1 z y = (legA z * legB z * y + legB z * d z) / A0 z y - z * nu z y := by
      unfold lam1; exact mul_div_cancel₀ _ ha0.ne'
    have h1 : legA z * legB z * (lam1 z y + lam2 z y + 2 * nu z y) =
        legB z * (legA z * lam1 z y) + legA z * (legB z * eta z y) +
          (2 * legA z - legA z ^ 2) * (legB z * nu z y) := by
      unfold lam2; ring
    rw [h1, hlam1, heta]
    have h2 : legB z * ((legA z * legB z * y + legB z * d z) / A0 z y - z * nu z y) =
        legB z ^ 2 * (legA z * y + d z) / A0 z y - z * (legB z * nu z y) := by ring
    rw [h2, hb2, ha2]
    have h3 : legB z * nu z y = (k z - legA z * y) / B0 z y - d z / A0 z y := hnu
    have h4 : (2 * legA z - (1 - z) - z) = k z := by unfold k; ring
    calc
      z * (legA z * y + d z) / A0 z y - z * (legB z * nu z y) +
          legA z * ((legA z * d z - z * y) / A0 z y) +
          (2 * legA z - (1 - z)) * (legB z * nu z y)
        = (z * (legA z * y + d z) + legA z * (legA z * d z - z * y)) / A0 z y +
            (2 * legA z - (1 - z) - z) * (legB z * nu z y) := by ring
      _ = (z * (legA z * y + d z) + legA z * (legA z * d z - z * y)) / A0 z y +
            k z * ((k z - legA z * y) / B0 z y - d z / A0 z y) := by rw [h4, h3]
      _ = (z * d z + legA z ^ 2 * d z - k z * d z) / A0 z y +
            k z * (k z - legA z * y) / B0 z y := by ring
      _ = 2 * d z ^ 2 / A0 z y + k z * (k z - legA z * y) / B0 z y := by
        have hd_eq : z * d z + legA z ^ 2 * d z - k z * d z = 2 * d z ^ 2 := by
          rw [ha2]; unfold k d; ring
        rw [hd_eq]
  rw [hstep]
  have hA_part : 2 * d z ^ 2 / A0 z y = 2 * A0 z y - 2 * z * y ^ 2 / A0 z y := by
    conv_rhs => lhs; rw [← hA_inv]
    ring
  have hB_part : k z * (k z - legA z * y) / B0 z y =
      B0 z y - y * (y - legA z * k z) / B0 z y := by
    conv_rhs => lhs; rw [← hB_inv]
    have hk_eq : (y - legA z * k z) ^ 2 + z * k z ^ 2 - y * (y - legA z * k z) -
        k z * (k z - legA z * y) = k z ^ 2 * (z + legA z ^ 2 - 1) := by ring
    have h1 : z + legA z ^ 2 - 1 = 0 := by linarith only [ha2]
    rw [h1, mul_zero] at hk_eq
    field_simp [hB0.ne']
    linarith only [hk_eq]
  rw [hA_part, hB_part, F]
  ring

theorem sum_wCalib_eq_s26Mass {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) :
    ∑ f, wCalib z f = s26Mass z := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  have ha0 : 0 < legA z := legA_pos (by linarith only [hz1])
  have hb0 : 0 < legB z := legB_pos hz0
  have hR : legA z * legB z ≠ 0 := (mul_pos ha0 hb0).ne'
  simp only [wCalib, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Fin.succ_zero_eq_one, add_zero]
  have hmass := raw_mass_identity hz0 hz1 (yRoot z)
  rw [(yRoot_spec hz0 hz1).2, mul_zero, sub_zero] at hmass
  unfold s26Mass totalLength
  apply mul_left_cancel₀ hR
  rw [mul_div_cancel₀ _ hR]
  linear_combination hmass

theorem norm_sq_u_sub_nu_n0 {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) :
    ‖uVec z (yRoot z) - nu z (yRoot z) • n0Vec z‖ ^ 2 =
      1 + eta z (yRoot z) * residual z (yRoot z) := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  have hb0 : 0 < legB z := legB_pos hz0
  have hA0 : 0 < A0 z (yRoot z) := A0_pos hz0 hzle _
  have hB0 : 0 < B0 z (yRoot z) := B0_pos hz0 hz1 _
  have hbal := force_balance_raw hz0 hz1 (yRoot z)
  rw [(yRoot_spec hz0 hz1).2, zero_smul] at hbal
  have hsub : uVec z (yRoot z) - nu z (yRoot z) • n0Vec z =
      wVecCalib z (yRoot z) + eta z (yRoot z) • normal (legA z) (legB z) := by
    have h0 : uVec z (yRoot z) - wVecCalib z (yRoot z) - nu z (yRoot z) • n0Vec z -
        eta z (yRoot z) • normal (legA z) (legB z) = 0 :=
      smul_eq_zero.mp hbal |>.resolve_left hb0.ne'
    calc
      uVec z (yRoot z) - nu z (yRoot z) • n0Vec z
        = (uVec z (yRoot z) - wVecCalib z (yRoot z) - nu z (yRoot z) • n0Vec z -
            eta z (yRoot z) • normal (legA z) (legB z)) +
          (wVecCalib z (yRoot z) + eta z (yRoot z) • normal (legA z) (legB z)) := by abel
      _ = wVecCalib z (yRoot z) + eta z (yRoot z) • normal (legA z) (legB z) := by
        rw [h0, zero_add]
  have hw_eq : wVecCalib z (yRoot z) =
      (uVec z (yRoot z) - nu z (yRoot z) • n0Vec z) -
        eta z (yRoot z) • normal (legA z) (legB z) := by
    rw [hsub]; abel
  have h1 : (1 : ℝ) = ‖uVec z (yRoot z) - nu z (yRoot z) • n0Vec z‖ ^ 2 -
      2 * dot (eta z (yRoot z) • normal (legA z) (legB z))
        (uVec z (yRoot z) - nu z (yRoot z) • n0Vec z) +
      eta z (yRoot z) ^ 2 * ‖normal (legA z) (legB z)‖ ^ 2 := by
    calc
      (1 : ℝ) = ‖wVecCalib z (yRoot z)‖ ^ 2 := by rw [norm_wVecCalib hz0 hz1, one_pow]
      _ = dot (wVecCalib z (yRoot z)) (wVecCalib z (yRoot z)) := (dot_self _).symm
      _ = dot ((uVec z (yRoot z) - nu z (yRoot z) • n0Vec z) -
              eta z (yRoot z) • normal (legA z) (legB z))
            ((uVec z (yRoot z) - nu z (yRoot z) • n0Vec z) -
              eta z (yRoot z) • normal (legA z) (legB z)) := by rw [hw_eq]
      _ = dot (uVec z (yRoot z) - nu z (yRoot z) • n0Vec z)
            (uVec z (yRoot z) - nu z (yRoot z) • n0Vec z) -
          2 * dot (eta z (yRoot z) • normal (legA z) (legB z))
            (uVec z (yRoot z) - nu z (yRoot z) • n0Vec z) +
          dot (eta z (yRoot z) • normal (legA z) (legB z))
            (eta z (yRoot z) • normal (legA z) (legB z)) := by
        simp only [sub_dot, dot_sub, dot_comm (uVec z (yRoot z) - nu z (yRoot z) • n0Vec z)]
        ring
      _ = ‖uVec z (yRoot z) - nu z (yRoot z) • n0Vec z‖ ^ 2 -
          2 * dot (eta z (yRoot z) • normal (legA z) (legB z))
            (uVec z (yRoot z) - nu z (yRoot z) • n0Vec z) +
          eta z (yRoot z) ^ 2 * ‖normal (legA z) (legB z)‖ ^ 2 := by
        simp only [dot_self, smul_dot, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [normal_norm (legs_sq hz0.le hzle), one_pow, mul_one, smul_dot] at h1
  have hdotN : dot (normal (legA z) (legB z)) (uVec z (yRoot z) - nu z (yRoot z) • n0Vec z) =
      (legB z * yRoot z / A0 z (yRoot z)) - legA z * nu z (yRoot z) := by
    rw [dot_sub, dot_smul, dot_normal_n0Vec hz0.le, uVec, dot_smul,
      dot_normal_vertexV hz0.le hzle]
    ring
  have hres : 2 * dot (normal (legA z) (legB z)) (uVec z (yRoot z) - nu z (yRoot z) • n0Vec z) -
      eta z (yRoot z) = residual z (yRoot z) := by
    rw [hdotN]
    unfold residual eta nu d k
    have hb2 := legB_sq hz0.le
    have hb3 : legB z ^ 3 = z * legB z := by rw [pow_succ, hb2]
    have hb5 : legB z ^ 5 = z ^ 2 * legB z := by
      rw [show (5 : ℕ) = 4 + 1 from rfl, pow_add, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hb2, pow_one]
    field_simp [hb0.ne', hA0.ne', hB0.ne']
    ring_nf
    simp only [hb2, hb3, hb5]
    ring
  rw [← hres]
  linarith only [h1]

/-! ### Quadratic barrier `residual z (yRoot z) ≤ 0` on `[121/500, 1/4]` -/

private noncomputable def yBar (z : ℝ) : ℝ := 8 * legA z ^ 2 / 3 - 2 * legA z

private theorem legA_slab_121 {z : ℝ} (hz0 : 121 / 500 ≤ z) (hz1 : z ≤ 1 / 4) :
    legA z ∈ Set.Icc (866 / 1000 : ℝ) (872 / 1000) := by
  have ha0 : 0 ≤ legA z := Real.sqrt_nonneg _
  have ha2 := legA_sq (by linarith only [hz1])
  constructor
  · have h : (866 / 1000 : ℝ) ^ 2 ≤ legA z ^ 2 := by rw [ha2]; linarith only [hz1]
    nlinarith only [ha0, h]
  · have h : legA z ^ 2 ≤ (872 / 1000 : ℝ) ^ 2 := by rw [ha2]; linarith only [hz0]
    nlinarith only [ha0, h]

private theorem yBar_mem {z : ℝ} (hz0 : 121 / 500 ≤ z) (hz1 : z ≤ 1 / 4) :
    yBar z ∈ Set.Icc (1 / 4 : ℝ) (3 / 10) := by
  have ha := legA_slab_121 hz0 hz1
  unfold yBar
  constructor <;> nlinarith only [ha.1, ha.2]

private theorem qF_red_pos {a : ℝ} (ha0 : 866 / 1000 ≤ a) (ha1 : a ≤ 872 / 1000) :
    0 < 2048 * a ^ 7 / 81 - 2560 * a ^ 6 / 81 - 448 * a ^ 5 / 9 + 256 * a ^ 4 / 3 -
      20 * a ^ 3 / 9 - 464 * a ^ 2 / 9 + 265 * a / 9 - 5 := by
  let u := a - 87 / 100
  have hu : |u| ≤ 4 / 1000 := abs_le.mpr ⟨by dsimp [u]; linarith only [ha0], by dsimp [u]; linarith only [ha1]⟩
  have hu1 : |u| ≤ 1 := hu.trans (by norm_num)
  have hu_pow : ∀ n : ℕ, 2 ≤ n → |u ^ n| ≤ (4 / 1000) ^ 2 := fun n hn => by
    rw [abs_pow]
    have h : |u| ^ n ≤ |u| ^ 2 := pow_le_pow_of_le_one (abs_nonneg u) hu1 hn
    exact h.trans (pow_le_pow_left₀ (abs_nonneg u) hu 2)
  have h1 := abs_le.mp hu
  have h2 := abs_le.mp (hu_pow 2 (by decide))
  have h3 := abs_le.mp (hu_pow 3 (by decide))
  have h4 := abs_le.mp (hu_pow 4 (by decide))
  have h5 := abs_le.mp (hu_pow 5 (by decide))
  have h6 := abs_le.mp (hu_pow 6 (by decide))
  have h7 := abs_le.mp (hu_pow 7 (by decide))
  have ha_eq : a = 87 / 100 + u := by dsimp [u]; ring
  rw [ha_eq]
  ring_nf
  linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]

private theorem qR_red_pos {a : ℝ} (ha0 : 866 / 1000 ≤ a) (ha1 : a ≤ 872 / 1000) :
    0 < 4096 * a ^ 9 / 81 - 8192 * a ^ 8 / 81 - 2048 * a ^ 7 / 27 + 640 * a ^ 6 / 3 +
      784 * a ^ 5 / 27 - 184 * a ^ 4 + 268 * a ^ 3 / 9 + 220 * a ^ 2 / 3 - 125 * a / 3 + 7 := by
  let u := a - 87 / 100
  have hu : |u| ≤ 4 / 1000 := abs_le.mpr ⟨by dsimp [u]; linarith only [ha0], by dsimp [u]; linarith only [ha1]⟩
  have hu1 : |u| ≤ 1 := hu.trans (by norm_num)
  have hu_pow : ∀ n : ℕ, 2 ≤ n → |u ^ n| ≤ (4 / 1000) ^ 2 := fun n hn => by
    rw [abs_pow]
    have h : |u| ^ n ≤ |u| ^ 2 := pow_le_pow_of_le_one (abs_nonneg u) hu1 hn
    exact h.trans (pow_le_pow_left₀ (abs_nonneg u) hu 2)
  have h1 := abs_le.mp hu
  have h2 := abs_le.mp (hu_pow 2 (by decide))
  have h3 := abs_le.mp (hu_pow 3 (by decide))
  have h4 := abs_le.mp (hu_pow 4 (by decide))
  have h5 := abs_le.mp (hu_pow 5 (by decide))
  have h6 := abs_le.mp (hu_pow 6 (by decide))
  have h7 := abs_le.mp (hu_pow 7 (by decide))
  have h8 := abs_le.mp (hu_pow 8 (by decide))
  have h9 := abs_le.mp (hu_pow 9 (by decide))
  have ha_eq : a = 87 / 100 + u := by dsimp [u]; ring
  rw [ha_eq]
  ring_nf
  linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
    h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2]

private theorem F_yBar_nonneg {z : ℝ} (hz0 : 121 / 500 ≤ z) (hz1 : z ≤ 1 / 4) :
    0 ≤ F z (yBar z) := by
  have hzpos : 0 < z := by linarith only [hz0]
  have hzlt : z < 3 / 4 := by linarith only [hz1]
  have hzle : z ≤ 1 := by linarith only [hz1]
  have ha := legA_slab_121 hz0 hz1
  have hy := yBar_mem hz0 hz1
  have hA0 : 0 < A0 z (yBar z) := A0_pos hzpos hzle _
  have hB0 : 0 < B0 z (yBar z) := B0_pos hzpos hzlt _
  have hak : yBar z < legA z * k z := by
    unfold k
    nlinarith only [ha.1, hy.2]
  have hF_iff : 0 ≤ F z (yBar z) ↔
      (legA z * k z - yBar z) * A0 z (yBar z) ≤ 2 * z * yBar z * B0 z (yBar z) := by
    unfold F
    rw [div_add_div _ _ hA0.ne' hB0.ne', le_div_iff₀ (mul_pos hA0 hB0), zero_mul]
    constructor <;> intro h <;> linarith only [h]
  rw [hF_iff]
  apply (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr hak.le) hA0.le)
    (mul_nonneg (mul_nonneg (by positivity) (by linarith only [hy.1])) hB0.le)).mp
  rw [mul_pow, mul_pow, A0_sq hzpos.le, B0_sq hzpos.le]
  have hdiff : (2 * z * yBar z) ^ 2 * ((yBar z - legA z * k z) ^ 2 + z * k z ^ 2) -
      (legA z * k z - yBar z) ^ 2 * (z * yBar z ^ 2 + d z ^ 2) =
      (1 - legA z) * (4 * legA z ^ 2 - 3) * (legA z ^ 2 *
        (2048 * legA z ^ 7 / 81 - 2560 * legA z ^ 6 / 81 - 448 * legA z ^ 5 / 9 +
          256 * legA z ^ 4 / 3 - 20 * legA z ^ 3 / 9 - 464 * legA z ^ 2 / 9 +
          265 * legA z / 9 - 5)) := by
    have hz_eq : z = 1 - legA z ^ 2 := by linarith only [legA_sq hzle]
    unfold k d
    set a := legA z
    have hy_eq : yBar z = 8 * a ^ 2 / 3 - 2 * a := rfl
    rw [hy_eq, hz_eq]
    ring
  have h1a : 0 ≤ 1 - legA z := by linarith only [ha.2]
  have h4a : 0 ≤ 4 * legA z ^ 2 - 3 := by rw [legA_sq hzle]; linarith only [hz1]
  have hq := qF_red_pos ha.1 ha.2
  have hprod : 0 ≤ (1 - legA z) * (4 * legA z ^ 2 - 3) * (legA z ^ 2 *
      (2048 * legA z ^ 7 / 81 - 2560 * legA z ^ 6 / 81 - 448 * legA z ^ 5 / 9 +
        256 * legA z ^ 4 / 3 - 20 * legA z ^ 3 / 9 - 464 * legA z ^ 2 / 9 +
        265 * legA z / 9 - 5)) :=
    mul_nonneg (mul_nonneg h1a h4a) (mul_nonneg (sq_nonneg _) hq.le)
  linarith only [hdiff, hprod]

private theorem residual_yBar_nonpos {z : ℝ} (hz0 : 121 / 500 ≤ z) (hz1 : z ≤ 1 / 4) :
    residual z (yBar z) ≤ 0 := by
  have hzpos : 0 < z := by linarith only [hz0]
  have hzlt : z < 3 / 4 := by linarith only [hz1]
  have hzle : z ≤ 1 := by linarith only [hz1]
  have ha := legA_slab_121 hz0 hz1
  have hb0 : 0 < legB z := legB_pos hzpos
  have hy := yBar_mem hz0 hz1
  have hA0 : 0 < A0 z (yBar z) := A0_pos hzpos hzle _
  have hB0 : 0 < B0 z (yBar z) := B0_pos hzpos hzlt _
  have hka : legA z * yBar z < k z := by unfold k; nlinarith only [ha.1, hy.2]
  have h3z : 0 ≤ 3 * z * yBar z + legA z * d z := by
    have hd : 0 ≤ d z := (d_pos hzpos hzle).le
    have ha0 : 0 ≤ legA z := by linarith only [ha.1]
    have hy0 : 0 ≤ yBar z := by linarith only [hy.1]
    positivity
  have hres_iff : residual z (yBar z) ≤ 0 ↔
      (3 * z * yBar z + legA z * d z) * B0 z (yBar z) ≤
        2 * legA z * (k z - legA z * yBar z) * A0 z (yBar z) := by
    unfold residual
    rw [div_add_div _ _ (mul_pos hb0 hA0).ne' (mul_pos hb0 hB0).ne',
      div_le_iff₀ (mul_pos (mul_pos hb0 hA0) (mul_pos hb0 hB0)), zero_mul]
    constructor <;> intro h <;> nlinarith only [h, hb0]
  rw [hres_iff]
  apply (sq_le_sq₀ (mul_nonneg h3z hB0.le)
    (mul_nonneg (mul_nonneg (by linarith only [ha.1]) (sub_nonneg.mpr hka.le)) hA0.le)).mp
  rw [mul_pow, mul_pow, A0_sq hzpos.le, B0_sq hzpos.le]
  have hdiff : (2 * legA z * (k z - legA z * yBar z)) ^ 2 * (z * yBar z ^ 2 + d z ^ 2) -
      (3 * z * yBar z + legA z * d z) ^ 2 * ((yBar z - legA z * k z) ^ 2 + z * k z ^ 2) =
      (1 - legA z) * (4 * legA z ^ 2 - 3) * (legA z ^ 2 *
        (4096 * legA z ^ 9 / 81 - 8192 * legA z ^ 8 / 81 - 2048 * legA z ^ 7 / 27 +
          640 * legA z ^ 6 / 3 + 784 * legA z ^ 5 / 27 - 184 * legA z ^ 4 +
          268 * legA z ^ 3 / 9 + 220 * legA z ^ 2 / 3 - 125 * legA z / 3 + 7)) := by
    have hz_eq : z = 1 - legA z ^ 2 := by linarith only [legA_sq hzle]
    unfold k d
    set a := legA z
    have hy_eq : yBar z = 8 * a ^ 2 / 3 - 2 * a := rfl
    rw [hy_eq, hz_eq]
    ring
  have h1a : 0 ≤ 1 - legA z := by linarith only [ha.2]
  have h4a : 0 ≤ 4 * legA z ^ 2 - 3 := by rw [legA_sq hzle]; linarith only [hz1]
  have hq := qR_red_pos ha.1 ha.2
  have hprod : 0 ≤ (1 - legA z) * (4 * legA z ^ 2 - 3) * (legA z ^ 2 *
      (4096 * legA z ^ 9 / 81 - 8192 * legA z ^ 8 / 81 - 2048 * legA z ^ 7 / 27 +
        640 * legA z ^ 6 / 3 + 784 * legA z ^ 5 / 27 - 184 * legA z ^ 4 +
        268 * legA z ^ 3 / 9 + 220 * legA z ^ 2 / 3 - 125 * legA z / 3 + 7)) :=
    mul_nonneg (mul_nonneg h1a h4a) (mul_nonneg (sq_nonneg _) hq.le)
  linarith only [hdiff, hprod]

private theorem residual_mono_on_slab {z : ℝ} (hz0 : 121 / 500 ≤ z) (hz1 : z ≤ 1 / 4)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Set.Icc (1 / 4 : ℝ) (3 / 10))
    (hy₂ : y₂ ∈ Set.Icc (1 / 4 : ℝ) (3 / 10)) (hle : y₁ ≤ y₂) :
    residual z y₁ ≤ residual z y₂ := by
  have hzpos : 0 < z := by linarith only [hz0]
  have hzlt : z < 3 / 4 := by linarith only [hz1]
  have hzle : z ≤ 1 := by linarith only [hz1]
  have ha := legA_slab_121 hz0 hz1
  have hb0 : 0 < legB z := legB_pos hzpos
  have hA1 : 0 < A0 z y₁ := A0_pos hzpos hzle y₁
  have hA2 : 0 < A0 z y₂ := A0_pos hzpos hzle y₂
  have hB1 : 0 < B0 z y₁ := B0_pos hzpos hzlt y₁
  have hB2 : 0 < B0 z y₂ := B0_pos hzpos hzlt y₂
  set a := legA z
  have ha0_nn : 0 ≤ a := by linarith only [ha.1]
  have hz_eq : z = 1 - a ^ 2 := by linarith only [legA_sq hzle]
  have hterm1 : (3 * z * y₁ + a * d z) / (legB z * A0 z y₁) ≤
      (3 * z * y₂ + a * d z) / (legB z * A0 z y₂) := by
    rw [div_le_div_iff₀ (mul_pos hb0 hA1) (mul_pos hb0 hA2)]
    have hmul : (3 * z * y₁ + a * d z) * A0 z y₂ ≤
        (3 * z * y₂ + a * d z) * A0 z y₁ := by
      have hnn1 : 0 ≤ (3 * z * y₁ + a * d z) * A0 z y₂ := by
        have : 0 ≤ d z := (d_pos hzpos hzle).le
        have : 0 ≤ y₁ := by linarith only [hy₁.1]
        positivity
      have hnn2 : 0 ≤ (3 * z * y₂ + a * d z) * A0 z y₁ := by
        have : 0 ≤ d z := (d_pos hzpos hzle).le
        have : 0 ≤ y₂ := by linarith only [hy₂.1]
        positivity
      apply (sq_le_sq₀ hnn1 hnn2).mp
      rw [mul_pow, mul_pow, A0_sq hzpos.le, A0_sq hzpos.le]
      have hdiff : (3 * z * y₂ + a * d z) ^ 2 * (z * y₁ ^ 2 + d z ^ 2) -
          (3 * z * y₁ + a * d z) ^ 2 * (z * y₂ ^ 2 + d z ^ 2) =
          (1 - a) ^ 3 * (1 + a) * (y₂ - y₁) *
            (6 * a * (1 - a) + (9 - 10 * a ^ 2) * (y₁ + y₂) -
              6 * a * (a + 1) * y₁ * y₂) := by
        have hd_eq : d z = 1 - a := rfl
        rw [hd_eq, hz_eq]
        ring
      have hfac1 : 0 ≤ (1 - a) ^ 3 * (1 + a) * (y₂ - y₁) :=
        mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [ha.2]) 3)
          (by linarith only [ha.1])) (sub_nonneg.mpr hle)
      have hfac2 : 0 ≤ 6 * a * (1 - a) + (9 - 10 * a ^ 2) * (y₁ + y₂) -
          6 * a * (a + 1) * y₁ * y₂ := by
        have ha1 : 6 * a * (1 - a) ≥ 6 * (866 / 1000) * (128 / 1000) := by
          nlinarith only [ha.1, ha.2]
        have ha2 : (9 - 10 * a ^ 2) * (y₁ + y₂) ≥ (9 - 10 * (872 / 1000) ^ 2) * (1 / 2) := by
          have h1 : 9 - 10 * (872 / 1000 : ℝ) ^ 2 ≤ 9 - 10 * a ^ 2 := by nlinarith only [ha.1, ha.2]
          have h2 : (1 / 2 : ℝ) ≤ y₁ + y₂ := by linarith only [hy₁.1, hy₂.1]
          nlinarith only [h1, h2]
        have ha3 : 6 * a * (a + 1) * y₁ * y₂ ≤
            6 * (872 / 1000) * (872 / 1000 + 1) * (3 / 10) * (3 / 10) := by
          have hp2 : 6 * a * (a + 1) ≤ 6 * (872 / 1000) * (872 / 1000 + 1) := by
            nlinarith only [ha.1, ha.2]
          have hp3 : y₁ * y₂ ≤ (3 / 10) * (3 / 10) :=
            mul_le_mul hy₁.2 hy₂.2 (by linarith only [hy₂.1]) (by norm_num)
          have hp4 : 6 * a * (a + 1) * (y₁ * y₂) ≤
              6 * (872 / 1000) * (872 / 1000 + 1) * ((3 / 10) * (3 / 10)) :=
            mul_le_mul hp2 hp3 (mul_nonneg (by linarith only [hy₁.1]) (by linarith only [hy₂.1]))
              (by norm_num)
          linarith only [hp4]
        linarith only [ha1, ha2, ha3]
      linarith only [hdiff, mul_nonneg hfac1 hfac2]
    calc
      (3 * z * y₁ + a * d z) * (legB z * A0 z y₂)
        = (3 * z * y₁ + a * d z) * A0 z y₂ * legB z := by ring
      _ ≤ (3 * z * y₂ + a * d z) * A0 z y₁ * legB z := mul_le_mul_of_nonneg_right hmul hb0.le
      _ = (3 * z * y₂ + a * d z) * (legB z * A0 z y₁) := by ring
  have hterm2 : 2 * a * (a * y₁ - k z) / (legB z * B0 z y₁) ≤
      2 * a * (a * y₂ - k z) / (legB z * B0 z y₂) := by
    rw [div_le_div_iff₀ (mul_pos hb0 hB1) (mul_pos hb0 hB2)]
    have hka1 : 0 ≤ k z - a * y₁ := by unfold k; nlinarith only [ha.1, hy₁.2]
    have hka2 : 0 ≤ k z - a * y₂ := by unfold k; nlinarith only [ha.1, hy₂.2]
    have hmul : (k z - a * y₂) * B0 z y₁ ≤ (k z - a * y₁) * B0 z y₂ := by
      apply (sq_le_sq₀ (mul_nonneg hka2 hB1.le) (mul_nonneg hka1 hB2.le)).mp
      rw [mul_pow, mul_pow, B0_sq hzpos.le, B0_sq hzpos.le]
      have hdiff : (k z - a * y₁) ^ 2 * ((y₂ - a * k z) ^ 2 + z * k z ^ 2) -
          (k z - a * y₂) ^ 2 * ((y₁ - a * k z) ^ 2 + z * k z ^ 2) =
          (1 - a) * (1 + a) * (2 * a - 1) * (y₂ - y₁) *
            ((2 * a - 1) * (y₁ + y₂) - 2 * a * y₁ * y₂) := by
        have hk_eq : k z = 2 * a - 1 := rfl
        rw [hk_eq, hz_eq]
        ring
      have hfac1 : 0 ≤ (1 - a) * (1 + a) * (2 * a - 1) * (y₂ - y₁) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [ha.2]) (by linarith only [ha.1]))
          (by linarith only [ha.1])) (sub_nonneg.mpr hle)
      have hfac2 : 0 ≤ (2 * a - 1) * (y₁ + y₂) - 2 * a * y₁ * y₂ := by
        have h1 : 0 ≤ y₁ * (2 * a - 1 - a * y₂) :=
          mul_nonneg (by linarith only [hy₁.1]) (by nlinarith only [ha.1, ha.2, hy₂.2])
        have h2 : 0 ≤ y₂ * (2 * a - 1 - a * y₁) :=
          mul_nonneg (by linarith only [hy₂.1]) (by nlinarith only [ha.1, ha.2, hy₁.2])
        linarith only [h1, h2]
      linarith only [hdiff, mul_nonneg hfac1 hfac2]
    have ha0 : 0 ≤ 2 * a * legB z := mul_nonneg (by linarith only [ha.1]) hb0.le
    calc
      2 * a * (a * y₁ - k z) * (legB z * B0 z y₂)
        = -(2 * a * legB z * ((k z - a * y₁) * B0 z y₂)) := by ring
      _ ≤ -(2 * a * legB z * ((k z - a * y₂) * B0 z y₁)) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hmul ha0)
      _ = 2 * a * (a * y₂ - k z) * (legB z * B0 z y₁) := by ring
  unfold residual
  exact add_le_add hterm1 hterm2

theorem yRoot_mem_slab_121 {z : ℝ} (hz0 : 121 / 500 ≤ z) (hz1 : z ≤ 1 / 4) :
    yRoot z ∈ Set.Icc (1 / 4 : ℝ) (3 / 10) := by
  have hzpos : 0 < z := by linarith only [hz0]
  have hzlt : z < 3 / 4 := by linarith only [hz1]
  have h1 : (1 / 5 : ℝ) ≤ z := by linarith only [hz0]
  have hlo := (yRoot_mem_slab h1 hz1).1
  have hyBar := yBar_mem hz0 hz1
  have hF := F_yBar_nonneg hz0 hz1
  rw [← (yRoot_spec hzpos hzlt).2] at hF
  have hle : yRoot z ≤ yBar z := (F_strictMono hzpos hzlt).le_iff_le.mp hF
  exact ⟨hlo, hle.trans hyBar.2⟩

theorem residual_yRoot_nonpos {z : ℝ} (hz0 : 121 / 500 ≤ z) (hz1 : z ≤ 1 / 4) :
    residual z (yRoot z) ≤ 0 := by
  have hzpos : 0 < z := by linarith only [hz0]
  have hzlt : z < 3 / 4 := by linarith only [hz1]
  have hyR := yRoot_mem_slab_121 hz0 hz1
  have hyB := yBar_mem hz0 hz1
  have hF := F_yBar_nonneg hz0 hz1
  rw [← (yRoot_spec hzpos hzlt).2] at hF
  have hle : yRoot z ≤ yBar z := (F_strictMono hzpos hzlt).le_iff_le.mp hF
  exact (residual_mono_on_slab hz0 hz1 hyR hyB hle).trans (residual_yBar_nonpos hz0 hz1)

/-! ### Analytic template-mask identities for `S27.prefixForce` -/

private theorem forceAtLabel_independent (z l q : ℝ) (j : Fin 25) :
    S27.forceAtLabel z l q 1 (wCalib z) (splitCalib z) j =
      S27.forceAtLabel z 0 0 1 (wCalib z) (splitCalib z) j := by
  unfold S27.forceAtLabel
  apply Finset.sum_congr rfl
  intro i _
  cases i with
  | inl fi =>
    rcases fi with ⟨f, i⟩
    fin_cases f <;> simp [S27.sourceForce, wCalib, S27.forestNormal, S27.forestAngle]
  | inr k => rfl

theorem wCalib_force_independent (z l q : ℝ) (n : ℂ) (mask : ℕ) :
    S27.prefixForce z l q n (wCalib z) (splitCalib z) mask =
      S27.prefixForce z 0 0 1 (wCalib z) (splitCalib z) mask * n := by
  simp only [S27.prefixForce, S27.forceAtLabel_in_frame z l q n,
    forceAtLabel_independent, ← Finset.sum_mul]

theorem calib_nonzero_label {z l q : ℝ} {n : ℂ} (u : S27.AtomicSource)
    (h : S27.sourceForce z l q n (wCalib z) (splitCalib z) u ≠ 0) :
    S27.sourceLabel u ∈ S27.EndpointOrder.alphabet11 := by
  cases u with
  | inl fi =>
    rcases fi with ⟨f, i⟩
    fin_cases f <;> first | (fin_cases i <;> decide) |
      (exfalso; apply h; simp [S27.sourceForce, wCalib])
  | inr i => fin_cases i <;> decide

theorem frame_force_of_mask (z : ℝ) (mask : ℕ) :
    normal (legA z) (legB z) * S27.prefixForce z 0 0 1 (wCalib z) (splitCalib z) mask =
      ((S27.maskLabels mask).map (fun j => normal (legA z) (legB z) *
        S27.forceAtLabel z 0 0 1 (wCalib z) (splitCalib z) j)).sum := by
  have hd : (S27.maskLabels mask).toFinset =
      Finset.univ.filter (fun i : Fin 25 => mask.testBit i.val) := by
    ext i; simp [S27.maskLabels]
  have hnd : (S27.maskLabels mask).Nodup := (List.nodup_finRange _).filter _
  unfold S27.prefixForce
  rw [← hd, ← S27.list_signed_sum _ _ hnd]
  induction (S27.maskLabels mask) with
  | nil => simp
  | cons a as ih => simp [mul_add, ih]

theorem norm_prefixForce_of_frame {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4)
    (l q : ℝ) {n : ℂ} (hn : ‖n‖ = 1) (mask : ℕ) {v : ℂ} (hv : ‖v‖ ≤ 1)
    (heq : normal (legA z) (legB z) *
      S27.prefixForce z 0 0 1 (wCalib z) (splitCalib z) mask = v) :
    ‖S27.prefixForce z l q n (wCalib z) (splitCalib z) mask‖ ≤ 1 := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  have hN : ‖normal (legA z) (legB z)‖ = 1 := normal_norm (legs_sq hz0.le hzle)
  rw [wCalib_force_independent, norm_mul, hn, mul_one]
  have hnorm : ‖S27.prefixForce z 0 0 1 (wCalib z) (splitCalib z) mask‖ = ‖v‖ := by
    rw [← heq, norm_mul, hN, one_mul]
  rw [hnorm]
  exact hv

noncomputable def frameLoad (z : ℝ) (j : Fin 25) : ℂ :=
  let a := legA z
  let b := legB z
  let l1 := lam1 z (yRoot z)
  let l2 := lam2 z (yRoot z)
  let nv := nu z (yRoot z)
  let ev := eta z (yRoot z)
  if j = 0 then ⟨b * (l1 + a * nv - ev), a * (l1 + a * nv - ev)⟩
  else if j = 3 then ⟨0, a * l2⟩
  else if j = 5 then ⟨-(a * b * nv), z * nv⟩
  else if j = 8 then ⟨-(b * l1), 0⟩
  else if j = 9 then ⟨-(2 * a * b * nv), nv * (2 * z - 1)⟩
  else if j = 12 then ⟨-(b * (l2 + a * nv)), -(a * (l2 + a * nv))⟩
  else if j = 15 then ⟨0, -(a * l1)⟩
  else if j = 17 then ⟨a * b * nv, -(z * nv)⟩
  else if j = 20 then ⟨b * l2, 0⟩
  else if j = 21 then ⟨2 * a * b * nv, nv * (1 - 2 * z)⟩
  else if j = 24 then ⟨b * ev, a * ev⟩
  else 0

set_option maxHeartbeats 1000000 in
theorem frameLoad_eq {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (j : Fin 25) :
    normal (legA z) (legB z) * S27.forceAtLabel z 0 0 1 (wCalib z) (splitCalib z) j =
      frameLoad z j := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  have ha2 := legA_sq hzle
  have hb2 := legB_sq hz0.le
  have ha3 : legA z ^ 3 = (1 - z) * legA z := by rw [pow_succ, ha2]
  have ha4 : legA z ^ 4 = (1 - z) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ha2]
  have hb3 : legB z ^ 3 = z * legB z := by rw [pow_succ, hb2]
  have hb4 : legB z ^ 4 = z ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hb2]
  have h1 := legs_sq hz0.le hzle
  have hcis : cis (-Real.arcsin (legB z)) = ⟨legA z, -legB z⟩ := by
    apply Complex.ext
    · simpa [cis_re, Real.cos_neg, S28.theta] using S28.theta_cos ⟨hz0, by linarith only [hz1]⟩
    · simpa [cis_im, Real.sin_neg, S28.theta] using S28.theta_sin ⟨hz0, by linarith only [hz1]⟩
  have hcis_pi : cis (Real.pi - Real.arcsin (legB z)) = ⟨-legA z, legB z⟩ := by
    rw [show Real.pi - Real.arcsin (legB z) = -Real.arcsin (legB z) + Real.pi by ring,
      cis_add_pi, hcis]
    apply Complex.ext <;> simp
  unfold S27.forceAtLabel
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases j <;>
    simp (config := { maxSteps := 800000 }) [S27.sourceLabel, S27.sourceForce, wCalib, splitCalib,
      S27.labelOf, S27.forestVector, S27.forestNormal, S27.forestAngle,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
      frameLoad, normal, firstNormal, secondNormal, hcis, hcis_pi,
      cis_zero, cis_pi] <;>
    apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.smul_re, Complex.smul_im,
      Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul] <;>
    (ring_nf; try simp only [ha2, ha3, ha4, hb2, hb3, hb4]; ring)

private theorem frameLoad_0 (z : ℝ) : frameLoad z 0 =
    ⟨legB z * (lam1 z (yRoot z) + legA z * nu z (yRoot z) - eta z (yRoot z)),
      legA z * (lam1 z (yRoot z) + legA z * nu z (yRoot z) - eta z (yRoot z))⟩ := by simp [frameLoad]
private theorem frameLoad_3 (z : ℝ) : frameLoad z 3 = ⟨0, legA z * lam2 z (yRoot z)⟩ := by simp [frameLoad]
private theorem frameLoad_5 (z : ℝ) : frameLoad z 5 =
    ⟨-(legA z * legB z * nu z (yRoot z)), z * nu z (yRoot z)⟩ := by simp [frameLoad]
private theorem frameLoad_8 (z : ℝ) : frameLoad z 8 = ⟨-(legB z * lam1 z (yRoot z)), 0⟩ := by simp [frameLoad]
private theorem frameLoad_9 (z : ℝ) : frameLoad z 9 =
    ⟨-(2 * legA z * legB z * nu z (yRoot z)), nu z (yRoot z) * (2 * z - 1)⟩ := by simp [frameLoad]
private theorem frameLoad_12 (z : ℝ) : frameLoad z 12 =
    ⟨-(legB z * (lam2 z (yRoot z) + legA z * nu z (yRoot z))),
      -(legA z * (lam2 z (yRoot z) + legA z * nu z (yRoot z)))⟩ := by simp [frameLoad]
private theorem frameLoad_15 (z : ℝ) : frameLoad z 15 = ⟨0, -(legA z * lam1 z (yRoot z))⟩ := by simp [frameLoad]
private theorem frameLoad_17 (z : ℝ) : frameLoad z 17 =
    ⟨legA z * legB z * nu z (yRoot z), -(z * nu z (yRoot z))⟩ := by simp [frameLoad]
private theorem frameLoad_20 (z : ℝ) : frameLoad z 20 = ⟨legB z * lam2 z (yRoot z), 0⟩ := by simp [frameLoad]
private theorem frameLoad_21 (z : ℝ) : frameLoad z 21 =
    ⟨2 * legA z * legB z * nu z (yRoot z), nu z (yRoot z) * (1 - 2 * z)⟩ := by simp [frameLoad]

private theorem mask297_labels : S27.maskLabels 297 = [0, 3, 5, 8] := by decide +kernel
private theorem mask1212416_labels : S27.maskLabels 1212416 = [15, 17, 20] := by decide +kernel
private theorem mask4905_labels : S27.maskLabels 4905 = [0, 3, 5, 8, 9, 12] := by decide +kernel
private theorem mask809_labels : S27.maskLabels 809 = [0, 3, 5, 8, 9] := by decide +kernel
private theorem mask3309568_labels : S27.maskLabels 3309568 = [15, 17, 20, 21] := by decide +kernel

theorem mask297_norm_le {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (l q : ℝ) {n : ℂ} (hn : ‖n‖ = 1) :
    ‖S27.prefixForce z l q n (wCalib z) (splitCalib z) 297‖ ≤ 1 := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  refine norm_prefixForce_of_frame hz0 hz1 l q hn 297 (norm_uVec hz0 hzle (yRoot z)).le ?_
  rw [frame_force_of_mask, mask297_labels]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [frameLoad_eq hz0 hz1 0, frameLoad_eq hz0 hz1 3, frameLoad_eq hz0 hz1 5,
    frameLoad_eq hz0 hz1 8, frameLoad_0, frameLoad_3, frameLoad_5, frameLoad_8]
  have ha0 : 0 < legA z := legA_pos (by linarith only [hz1])
  have hb0 : 0 < legB z := legB_pos hz0
  have hA0 : 0 < A0 z (yRoot z) := A0_pos hz0 hzle _
  have ha2 := legA_sq hzle
  have hb2 := legB_sq hz0.le
  apply Complex.ext <;>
    simp only [uVec, vertexV, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul, lam1, lam2, eta, nu, d, k] <;>
    field_simp [ha0.ne', hb0.ne', hA0.ne'] <;>
    ring_nf

theorem mask1212416_norm_le {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (l q : ℝ) {n : ℂ} (hn : ‖n‖ = 1) :
    ‖S27.prefixForce z l q n (wCalib z) (splitCalib z) 1212416‖ ≤ 1 := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  refine norm_prefixForce_of_frame hz0 hz1 l q hn 1212416
    (by rw [norm_neg]; exact (norm_uVec hz0 hzle (yRoot z)).le) ?_
  rw [frame_force_of_mask, mask1212416_labels]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [frameLoad_eq hz0 hz1 15, frameLoad_eq hz0 hz1 17, frameLoad_eq hz0 hz1 20,
    frameLoad_15, frameLoad_17, frameLoad_20]
  have ha0 : 0 < legA z := legA_pos (by linarith only [hz1])
  have hb0 : 0 < legB z := legB_pos hz0
  have hA0 : 0 < A0 z (yRoot z) := A0_pos hz0 hzle _
  have ha2 := legA_sq hzle
  have hb2 := legB_sq hz0.le
  apply Complex.ext <;>
    simp only [uVec, vertexV, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, lam1, lam2, eta, nu, d, k] <;>
    field_simp [ha0.ne', hb0.ne', hA0.ne'] <;>
    ring_nf

private theorem mask809_frame {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) :
    normal (legA z) (legB z) * S27.prefixForce z 0 0 1 (wCalib z) (splitCalib z) 809 =
      uVec z (yRoot z) - nu z (yRoot z) • n0Vec z := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  rw [frame_force_of_mask, mask809_labels]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [frameLoad_eq hz0 hz1 0, frameLoad_eq hz0 hz1 3, frameLoad_eq hz0 hz1 5,
    frameLoad_eq hz0 hz1 8, frameLoad_eq hz0 hz1 9,
    frameLoad_0, frameLoad_3, frameLoad_5, frameLoad_8, frameLoad_9]
  have ha0 : 0 < legA z := legA_pos (by linarith only [hz1])
  have hb0 : 0 < legB z := legB_pos hz0
  have hA0 : 0 < A0 z (yRoot z) := A0_pos hz0 hzle _
  have ha2 := legA_sq hzle
  have hb2 := legB_sq hz0.le
  apply Complex.ext <;>
    simp only [uVec, vertexV, n0Vec, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, lam1, lam2, eta, nu, d, k] <;>
    field_simp [ha0.ne', hb0.ne', hA0.ne'] <;>
    ring_nf

theorem mask4905_norm_le {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (l q : ℝ) {n : ℂ} (hn : ‖n‖ = 1) :
    ‖S27.prefixForce z l q n (wCalib z) (splitCalib z) 4905‖ ≤ 1 := by
  refine norm_prefixForce_of_frame hz0 hz1 l q hn 4905
    (norm_wVecCalib hz0 hz1 (yRoot z)).le ?_
  have hsplit : normal (legA z) (legB z) *
      S27.prefixForce z 0 0 1 (wCalib z) (splitCalib z) 4905 =
      (normal (legA z) (legB z) *
        S27.prefixForce z 0 0 1 (wCalib z) (splitCalib z) 809) +
        frameLoad z 12 := by
    rw [frame_force_of_mask, frame_force_of_mask, mask4905_labels, mask809_labels]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [frameLoad_eq hz0 hz1 0, frameLoad_eq hz0 hz1 3, frameLoad_eq hz0 hz1 5,
      frameLoad_eq hz0 hz1 8, frameLoad_eq hz0 hz1 9, frameLoad_eq hz0 hz1 12]
    abel
  rw [hsplit, mask809_frame hz0 hz1, frameLoad_12]
  have h12 : (⟨-(legB z * (lam2 z (yRoot z) + legA z * nu z (yRoot z))),
      -(legA z * (lam2 z (yRoot z) + legA z * nu z (yRoot z)))⟩ : ℂ) =
      -(eta z (yRoot z) • normal (legA z) (legB z)) := by
    apply Complex.ext <;>
      simp [lam2, normal, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring
  rw [h12]
  have hbal := force_balance_raw hz0 hz1 (yRoot z)
  rw [(yRoot_spec hz0 hz1).2, zero_smul] at hbal
  have h0 : uVec z (yRoot z) - wVecCalib z (yRoot z) - nu z (yRoot z) • n0Vec z -
      eta z (yRoot z) • normal (legA z) (legB z) = 0 :=
    (smul_eq_zero.mp hbal).resolve_left (legB_pos hz0).ne'
  calc
    uVec z (yRoot z) - nu z (yRoot z) • n0Vec z + -(eta z (yRoot z) • normal (legA z) (legB z))
      = wVecCalib z (yRoot z) + (uVec z (yRoot z) - wVecCalib z (yRoot z) -
          nu z (yRoot z) • n0Vec z - eta z (yRoot z) • normal (legA z) (legB z)) := by abel
    _ = wVecCalib z (yRoot z) := by rw [h0, add_zero]

theorem mask809_norm_le {z : ℝ} (hz0 : 121 / 500 ≤ z) (hz1 : z ≤ 1 / 4)
    (heta : 0 ≤ eta z (yRoot z)) (l q : ℝ) {n : ℂ} (hn : ‖n‖ = 1) :
    ‖S27.prefixForce z l q n (wCalib z) (splitCalib z) 809‖ ≤ 1 := by
  have hzpos : 0 < z := by linarith only [hz0]
  have hzlt : z < 3 / 4 := by linarith only [hz1]
  have hsq : ‖uVec z (yRoot z) - nu z (yRoot z) • n0Vec z‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, norm_sq_u_sub_nu_n0 hzpos hzlt]
    linarith only [mul_nonpos_of_nonneg_of_nonpos heta (residual_yRoot_nonpos hz0 hz1)]
  exact norm_prefixForce_of_frame hzpos hzlt l q hn 809 hsq (mask809_frame hzpos hzlt)

theorem mask3309568_norm_le {z : ℝ} (hz0 : 121 / 500 ≤ z) (hz1 : z ≤ 1 / 4)
    (heta : 0 ≤ eta z (yRoot z)) (l q : ℝ) {n : ℂ} (hn : ‖n‖ = 1) :
    ‖S27.prefixForce z l q n (wCalib z) (splitCalib z) 3309568‖ ≤ 1 := by
  have hzpos : 0 < z := by linarith only [hz0]
  have hzlt : z < 3 / 4 := by linarith only [hz1]
  have hsq : ‖-(uVec z (yRoot z) - nu z (yRoot z) • n0Vec z)‖ ≤ 1 := by
    rw [norm_neg]
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, norm_sq_u_sub_nu_n0 hzpos hzlt]
    linarith only [mul_nonpos_of_nonneg_of_nonpos heta (residual_yRoot_nonpos hz0 hz1)]
  refine norm_prefixForce_of_frame hzpos hzlt l q hn 3309568 hsq ?_
  rw [frame_force_of_mask, mask3309568_labels]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [frameLoad_eq hzpos hzlt 15, frameLoad_eq hzpos hzlt 17, frameLoad_eq hzpos hzlt 20,
    frameLoad_eq hzpos hzlt 21, frameLoad_15, frameLoad_17, frameLoad_20, frameLoad_21]
  have ha0 : 0 < legA z := legA_pos (by linarith only [hzlt])
  have hb0 : 0 < legB z := legB_pos hzpos
  have hA0 : 0 < A0 z (yRoot z) := A0_pos hzpos (by linarith only [hz1]) _
  have ha2 := legA_sq (by linarith only [hz1])
  have hb2 := legB_sq hzpos.le
  apply Complex.ext <;>
    simp only [uVec, vertexV, n0Vec, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, lam1, lam2, eta, nu, d, k] <;>
    field_simp [ha0.ne', hb0.ne', hA0.ne'] <;>
    ring_nf

end Bellman.SO2.S26