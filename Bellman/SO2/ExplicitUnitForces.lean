import Bellman.SO2.Model

/-!
# Explicit root-free unit forces for S21–S23

Direct translation of the explicit algebraic unit-force system from
`atlas_2026_11_02/middle_manual.md` ("共同的顯式單位力"), proving unit-norm
identities and radical domain nonnegativity on `0 < z ≤ 1 / 2`.
-/

namespace Bellman.SO2.ExplicitUnitForces

noncomputable def AStar (z : ℝ) : ℝ :=
  2 * legA z * legB z * (1 - 2 * z) * (1 - 4 * z)

def BStar (z : ℝ) : ℝ :=
  1 - 6 * z + 20 * z ^ 2 - 16 * z ^ 3

def denomPoly (z : ℝ) : ℝ :=
  1 - 8 * z + 24 * z ^ 2 - 16 * z ^ 3

theorem AStar_sq_add_BStar_sq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    AStar z ^ 2 + BStar z ^ 2 = denomPoly z := by
  unfold AStar BStar denomPoly
  have ha := legA_sq hz1
  have hb := legB_sq hz0
  calc
    (2 * legA z * legB z * (1 - 2 * z) * (1 - 4 * z)) ^ 2 +
        (1 - 6 * z + 20 * z ^ 2 - 16 * z ^ 3) ^ 2
      = 4 * (legA z ^ 2) * (legB z ^ 2) * (1 - 2 * z) ^ 2 * (1 - 4 * z) ^ 2 +
          (1 - 6 * z + 20 * z ^ 2 - 16 * z ^ 3) ^ 2 := by ring
    _ = 4 * (1 - z) * z * (1 - 2 * z) ^ 2 * (1 - 4 * z) ^ 2 +
          (1 - 6 * z + 20 * z ^ 2 - 16 * z ^ 3) ^ 2 := by rw [ha, hb]
    _ = 1 - 8 * z + 24 * z ^ 2 - 16 * z ^ 3 := by ring

theorem denomPoly_pos {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) : 0 < denomPoly z := by
  have hdecomp : denomPoly z = (1 - 4 * z) ^ 2 + 8 * z ^ 2 * (1 - 2 * z) := by
    unfold denomPoly
    ring
  rw [hdecomp]
  have h1 : 0 ≤ 1 - 2 * z := by linarith only [hz1]
  have h3 : 0 ≤ 8 * z ^ 2 * (1 - 2 * z) := by positivity
  by_cases hz4 : z = 1 / 4
  · subst hz4
    norm_num
  · have hpos : 0 < (1 - 4 * z) ^ 2 := sq_pos_iff.mpr (by intro h; apply hz4; linarith)
    linarith only [hpos, h3]

noncomputable def denom (z : ℝ) : ℝ :=
  Real.sqrt (denomPoly z)

theorem denom_pos {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) : 0 < denom z :=
  Real.sqrt_pos.2 (denomPoly_pos hz0 hz1)

theorem denom_sq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) : denom z ^ 2 = denomPoly z :=
  Real.sq_sqrt (denomPoly_pos hz0 hz1).le

noncomputable def uR (z : ℝ) : ℂ :=
  ⟨BStar z / denom z, -(AStar z / denom z)⟩

noncomputable def nR (z : ℝ) : ℂ :=
  ⟨(uR z).im, -(uR z).re⟩

theorem norm_uR {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) : ‖uR z‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply, one_pow]
  change (BStar z / denom z) * (BStar z / denom z) +
    (-(AStar z / denom z)) * (-(AStar z / denom z)) = 1
  rw [← sq, neg_mul_neg, ← sq, div_pow, div_pow, ← add_div, add_comm,
    AStar_sq_add_BStar_sq hz0 (by linarith only [hz1]), denom_sq hz0 hz1, div_self]
  exact (denomPoly_pos hz0 hz1).ne'

theorem norm_nR {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) : ‖nR z‖ = 1 := by
  have hsq : ‖uR z‖ ^ 2 = 1 := by rw [norm_uR hz0 hz1, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply, one_pow]
  change (uR z).im * (uR z).im + (-(uR z).re) * (-(uR z).re) = 1
  linarith only [hsq]

noncomputable def lam (z : ℝ) : ℝ :=
  2 * ((uR z).re * legB z + (uR z).im * legA z) / legB z

noncomputable def up (z : ℝ) : ℂ :=
  uR z - ⟨lam z * z, lam z * legA z * legB z⟩

noncomputable def nu (z : ℝ) : ℝ :=
  2 * ((up z).re * legA z + (up z).im * legB z)

noncomputable def u2 (z : ℝ) : ℂ :=
  up z - ⟨nu z * legA z, nu z * legB z⟩

noncomputable def wVec (z : ℝ) : ℂ :=
  u2 z - ⟨lam z * legA z ^ 2, -(lam z * legA z * legB z)⟩

noncomputable def u1 (z : ℝ) : ℂ :=
  ⟨-Real.sqrt (1 - z * nu z ^ 2), -(legB z * nu z)⟩

theorem norm_up {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) : ‖up z‖ = 1 := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  have hb : legB z ≠ 0 := (legB_pos hz0).ne'
  have hsq : ‖uR z‖ ^ 2 = 1 := by rw [norm_uR hz0.le hz1, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply, one_pow]
  change ((uR z).re - lam z * z) * ((uR z).re - lam z * z) +
    ((uR z).im - lam z * legA z * legB z) * ((uR z).im - lam z * legA z * legB z) = 1
  have hdot : (uR z).re * legB z + (uR z).im * legA z = lam z * legB z / 2 := by
    unfold lam
    field_simp [hb]
  have h2 : z * (uR z).re + legA z * legB z * (uR z).im =
      legB z * ((uR z).re * legB z + (uR z).im * legA z) := by
    have hb2 := legB_sq hz0.le
    calc
      z * (uR z).re + legA z * legB z * (uR z).im
        = legB z ^ 2 * (uR z).re + legA z * legB z * (uR z).im := by rw [hb2]
      _ = legB z * ((uR z).re * legB z + (uR z).im * legA z) := by ring
  have h3 : z ^ 2 + legA z ^ 2 * legB z ^ 2 = legB z ^ 2 := by
    have hb2 := legB_sq hz0.le
    have hs := legs_sq hz0.le hzle
    calc
      z ^ 2 + legA z ^ 2 * legB z ^ 2
        = (legB z ^ 2) ^ 2 + legA z ^ 2 * legB z ^ 2 := by rw [hb2]
      _ = legB z ^ 2 * (legA z ^ 2 + legB z ^ 2) := by ring
      _ = legB z ^ 2 := by rw [hs, mul_one]
  calc
    ((uR z).re - lam z * z) * ((uR z).re - lam z * z) +
        ((uR z).im - lam z * legA z * legB z) * ((uR z).im - lam z * legA z * legB z)
      = ((uR z).re * (uR z).re + (uR z).im * (uR z).im)
        - 2 * lam z * (z * (uR z).re + legA z * legB z * (uR z).im)
        + lam z ^ 2 * (z ^ 2 + legA z ^ 2 * legB z ^ 2) := by ring
    _ = 1 - 2 * lam z * (legB z * (lam z * legB z / 2)) + lam z ^ 2 * legB z ^ 2 := by
        rw [hsq, h2, hdot, h3]
    _ = 1 := by ring

theorem norm_u2 {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) : ‖u2 z‖ = 1 := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  have hsq : ‖up z‖ ^ 2 = 1 := by rw [norm_up hz0 hz1, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply, one_pow]
  change ((up z).re - nu z * legA z) * ((up z).re - nu z * legA z) +
    ((up z).im - nu z * legB z) * ((up z).im - nu z * legB z) = 1
  have hnu : (up z).re * legA z + (up z).im * legB z = nu z / 2 := by
    unfold nu
    ring
  calc
    ((up z).re - nu z * legA z) * ((up z).re - nu z * legA z) +
        ((up z).im - nu z * legB z) * ((up z).im - nu z * legB z)
      = ((up z).re * (up z).re + (up z).im * (up z).im)
        - 2 * nu z * ((up z).re * legA z + (up z).im * legB z)
        + nu z ^ 2 * (legA z ^ 2 + legB z ^ 2) := by ring
    _ = 1 - 2 * nu z * (nu z / 2) + nu z ^ 2 * 1 := by
        rw [hsq, hnu, legs_sq hz0.le hzle]
    _ = 1 := by ring

theorem lam_eq {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) :
    lam z = -2 * (8 * z ^ 2 - 8 * z + 1) / denom z := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  have hb : legB z ≠ 0 := (legB_pos hz0).ne'
  have hd : denom z ≠ 0 := (denom_pos hz0.le hz1).ne'
  have ha := legA_sq hzle
  unfold lam uR BStar AStar
  simp only
  have hnum : (1 - 6 * z + 20 * z ^ 2 - 16 * z ^ 3) / denom z * legB z +
      -(2 * legA z * legB z * (1 - 2 * z) * (1 - 4 * z) / denom z) * legA z =
      -(8 * z ^ 2 - 8 * z + 1) * legB z / denom z := by
    rw [div_mul_eq_mul_div, neg_mul, div_mul_eq_mul_div, ← neg_div, div_add_div_same]
    congr 1
    calc
      (1 - 6 * z + 20 * z ^ 2 - 16 * z ^ 3) * legB z +
          -(2 * legA z * legB z * (1 - 2 * z) * (1 - 4 * z) * legA z)
        = ((1 - 6 * z + 20 * z ^ 2 - 16 * z ^ 3) -
            2 * legA z ^ 2 * (1 - 2 * z) * (1 - 4 * z)) * legB z := by ring
      _ = -(8 * z ^ 2 - 8 * z + 1) * legB z := by rw [ha]; ring
  rw [hnum]
  field_simp [hb, hd]
  ring

theorem nu_eq {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) :
    nu z = -2 * legA z * (4 * z - 1) / denom z := by
  have hd : denom z ≠ 0 := (denom_pos hz0.le hz1).ne'
  have hb := legB_sq hz0.le
  have hre : (up z).re = (BStar z + 2 * (8 * z ^ 2 - 8 * z + 1) * z) / denom z := by
    unfold up; simp only [Complex.sub_re]; rw [lam_eq hz0 hz1]; unfold uR; simp only; ring
  have him : (up z).im = (-AStar z + 2 * (8 * z ^ 2 - 8 * z + 1) * legA z * legB z) / denom z := by
    unfold up; simp only [Complex.sub_im]; rw [lam_eq hz0 hz1]; unfold uR; simp only; ring
  unfold nu
  rw [hre, him]
  unfold BStar AStar
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div_same, mul_div_assoc']
  congr 1
  calc
    2 * ((1 - 6 * z + 20 * z ^ 2 - 16 * z ^ 3 + 2 * (8 * z ^ 2 - 8 * z + 1) * z) * legA z +
        (-(2 * legA z * legB z * (1 - 2 * z) * (1 - 4 * z)) +
          2 * (8 * z ^ 2 - 8 * z + 1) * legA z * legB z) * legB z)
      = 2 * legA z * ((1 - 6 * z + 20 * z ^ 2 - 16 * z ^ 3 + 2 * (8 * z ^ 2 - 8 * z + 1) * z) +
          (-2 * (1 - 2 * z) * (1 - 4 * z) + 2 * (8 * z ^ 2 - 8 * z + 1)) * legB z ^ 2) := by ring
    _ = -2 * legA z * (4 * z - 1) := by rw [hb]; ring

theorem wVec_coords {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) :
    (wVec z).re = -((2 * z - 1) * (8 * z ^ 2 - 10 * z + 1)) / denom z ∧
    (wVec z).im = -(4 * legA z * legB z * (z - 1) * (4 * z - 1)) / denom z := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  have hd : denom z ≠ 0 := (denom_pos hz0.le hz1).ne'
  have ha := legA_sq hzle
  unfold wVec u2 up
  simp only [Complex.sub_re, Complex.sub_im]
  rw [lam_eq hz0 hz1, nu_eq hz0 hz1]
  unfold uR BStar AStar
  simp only
  constructor
  · field_simp [hd]
    linear_combination (16 * z ^ 2 - 8 * z) * ha
  · field_simp [hd]
    ring

theorem norm_wVec {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) : ‖wVec z‖ = 1 := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  obtain ⟨hre, him⟩ := wVec_coords hz0 hz1
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, one_pow]
  rw [← sq, ← sq, div_pow, div_pow, ← add_div, denom_sq hz0.le hz1]
  rw [div_eq_one_iff_eq (denomPoly_pos hz0.le hz1).ne']
  have ha := legA_sq hzle
  have hb := legB_sq hz0.le
  calc
    (-((2 * z - 1) * (8 * z ^ 2 - 10 * z + 1))) ^ 2 +
        (-(4 * legA z * legB z * (z - 1) * (4 * z - 1))) ^ 2
      = ((2 * z - 1) * (8 * z ^ 2 - 10 * z + 1)) ^ 2 +
          16 * (legA z ^ 2) * (legB z ^ 2) * (z - 1) ^ 2 * (4 * z - 1) ^ 2 := by ring
    _ = ((2 * z - 1) * (8 * z ^ 2 - 10 * z + 1)) ^ 2 +
          16 * (1 - z) * z * (z - 1) ^ 2 * (4 * z - 1) ^ 2 := by rw [ha, hb]
    _ = denomPoly z := by unfold denomPoly; ring

theorem one_sub_z_nu_sq_nonneg {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) :
    0 ≤ 1 - z * nu z ^ 2 := by
  have hzle : z ≤ 1 := by linarith only [hz1]
  have hdp := denomPoly_pos hz0.le hz1
  rw [nu_eq hz0 hz1, div_pow, denom_sq hz0.le hz1]
  have ha := legA_sq hzle
  have hmul : (1 - z * ((-2 * legA z * (4 * z - 1)) ^ 2 / denomPoly z)) * denomPoly z =
      (1 - 2 * z) * ((1 - 2 * z) * ((1 - 4 * z) ^ 2 + 8 * z ^ 2) + 16 * z ^ 3) := by
    field_simp [hdp.ne']
    have hsq : (2 * legA z * (4 * z - 1)) ^ 2 = 4 * (legA z ^ 2) * (4 * z - 1) ^ 2 := by ring
    rw [hsq, ha]
    unfold denomPoly
    ring
  have h1 : 0 ≤ 1 - 2 * z := by linarith only [hz1]
  have h2 : 0 ≤ (1 - 2 * z) * ((1 - 4 * z) ^ 2 + 8 * z ^ 2) + 16 * z ^ 3 := by positivity
  have hprod : 0 ≤ (1 - z * ((-2 * legA z * (4 * z - 1)) ^ 2 / denomPoly z)) * denomPoly z := by
    rw [hmul]
    exact mul_nonneg h1 h2
  exact nonneg_of_mul_nonneg_left hprod hdp

theorem norm_u1 {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) : ‖u1 z‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply, one_pow]
  change (-Real.sqrt (1 - z * nu z ^ 2)) * (-Real.sqrt (1 - z * nu z ^ 2)) +
    (-(legB z * nu z)) * (-(legB z * nu z)) = 1
  rw [neg_mul_neg, ← sq, Real.sq_sqrt (one_sub_z_nu_sq_nonneg hz0 hz1), neg_mul_neg,
    show (legB z * nu z) * (legB z * nu z) = legB z ^ 2 * nu z ^ 2 by ring, legB_sq hz0.le]
  ring

end Bellman.SO2.ExplicitUnitForces
