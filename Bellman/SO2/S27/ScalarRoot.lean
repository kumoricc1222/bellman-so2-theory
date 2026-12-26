import Bellman.SO2.S28.Scalar

open Set

namespace Bellman.SO2.S27.ScalarRoot

noncomputable section

def a (z : ℝ) := Real.sqrt (1 - z)
def b (z : ℝ) := Real.sqrt z
def upper : ℝ := Real.sqrt (1 / 2)
def d (z u : ℝ) := Real.sqrt (1 - 4 * z * u ^ 2)
def v (u : ℝ) := Real.sqrt (1 - u ^ 2)
def domain (z : ℝ) := Icc (b z) upper

def residual (z u : ℝ) : ℝ :=
  2 * b z * (a z - b z * (3 - 4 * z) * u) / d z u -
    4 * a z * z + 2 * (a z) ^ 2 + ((2 * a z - 1) * b z * u - a z) / v u

private theorem radicands_pos {z u : ℝ}
    (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 8 / 25) (hu : u ∈ domain z) :
    0 < 1 - 4 * z * u ^ 2 ∧ 0 < 1 - u ^ 2 := by
  have hu0 : 0 ≤ u := (Real.sqrt_nonneg z).trans hu.1
  have hupper : upper ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hu2 : u ^ 2 ≤ 1 / 2 := by
    rw [← hupper]
    exact (sq_le_sq₀ hu0 (Real.sqrt_nonneg (1 / 2))).mpr hu.2
  have hz : 0 ≤ z := by linarith
  have hzu := mul_le_mul_of_nonneg_left hu2 hz
  constructor <;> linarith

private theorem ratio_hasDerivAt (r s t x : ℝ) (h : 0 < 1 - t * x ^ 2) :
    HasDerivAt (fun u : ℝ => (r + s * u) / Real.sqrt (1 - t * u ^ 2))
      ((s + t * r * x) / Real.sqrt (1 - t * x ^ 2) ^ 3) x := by
  have hx : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
  have hnum := (hx.const_mul s).const_add r
  have hrad := ((hx.pow 2).const_mul t).const_sub 1
  have hden := hrad.sqrt (ne_of_gt h)
  have hpos := Real.sqrt_pos.2 h
  have hsq := Real.sq_sqrt h.le
  convert hnum.div hden hpos.ne' using 1
  have heq : (s + t * r * x) = s * Real.sqrt (1 - t * x ^ 2) ^ 2 + (r + s * x) * t * x := by
    linear_combination -s * hsq
  rw [heq]
  field_simp [hpos.ne']
  linear_combination -(2 * (s + t*r*x) * Real.sqrt (1-t*x^2)) * hsq +
    -(2 * s * Real.sqrt (1-t*x^2)^3) * hsq

theorem residual_hasDerivAt {z u : ℝ}
    (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 8 / 25) (hu : u ∈ domain z) :
    HasDerivAt (residual z)
      (2 * (b z) ^ 2 * (4 * a z * b z * u - (3 - 4 * z)) / d z u ^ 3 +
        ((2 * a z - 1) * b z - a z * u) / v u ^ 3) u := by
  obtain ⟨hd, hv⟩ := radicands_pos hz0 hz1 hu
  have hb : (b z) ^ 2 = z := Real.sq_sqrt (by linarith)
  have h1 := (ratio_hasDerivAt (a z) (-(b z * (3 - 4 * z))) (4 * z) u hd).const_mul
    (2 * b z)
  have h2 := ratio_hasDerivAt (-a z) ((2 * a z - 1) * b z) 1 u
    (by simpa using hv)
  have h12 := ((h1.sub_const (4 * a z * z)).add_const (2 * (a z) ^ 2)).add h2
  convert h12 using 1
  · funext x
    unfold residual d v
    rw [show 1 * x ^ 2 = x ^ 2 by ring]
    ring
  · have hcoef :
        2 * b z * (-(b z * (3 - 4 * z)) + 4 * z * a z * u) =
          2 * (b z) ^ 2 * (4 * a z * b z * u - (3 - 4 * z)) := by
      linear_combination (-8 * b z * a z * u) * hb
    unfold d v
    rw [one_mul, ← mul_div_assoc, hcoef]
    ring

theorem residual_strictAntiOn {z : ℝ} (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 8 / 25) :
    StrictAntiOn (residual z) (domain z) := by
  have hcont : ContinuousOn (residual z) (domain z) :=
    fun u hu => (residual_hasDerivAt hz0 hz1 hu).continuousAt.continuousWithinAt
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
  intro u hu'
  have hu : u ∈ domain z := interior_subset hu'
  rw [(residual_hasDerivAt hz0 hz1 hu).deriv]
  obtain ⟨hd, hv⟩ := radicands_pos hz0 hz1 hu
  have ha0 : 0 ≤ a z := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b z := Real.sqrt_nonneg _
  have ha2 : (a z) ^ 2 = 1 - z := Real.sq_sqrt (by linarith)
  have hb2 : (b z) ^ 2 = z := Real.sq_sqrt (by linarith)
  have hupper : upper ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hupper1 : upper ≤ 3 / 4 := by nlinarith [sq_nonneg (upper - 3 / 4)]
  have hu0 : 0 ≤ u := hb0.trans hu.1
  have hu1 : u ≤ 3 / 4 := hu.2.trans hupper1
  have ha1 : a z < 1 := by nlinarith [sq_nonneg (a z - 1)]
  have hbpos : 0 < b z := Real.sqrt_pos.2 (by linarith)
  have hprod : 4 * a z * b z ≤ 2 := by nlinarith [sq_nonneg (a z - b z)]
  have hfirst : 4 * a z * b z * u - (3 - 4 * z) < 0 := by
    have hh := mul_le_mul_of_nonneg_right hprod hu0
    linarith
  have hsecond : (2 * a z - 1) * b z - a z * u < 0 := by
    have hh := mul_le_mul_of_nonneg_left hu.1 ha0
    have hh' := mul_neg_of_neg_of_pos (sub_neg.mpr ha1) hbpos
    nlinarith only [hh, hh']
  exact add_neg
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (pow_pos hbpos 2)) hfirst)
      (pow_pos (Real.sqrt_pos.2 hd) 3))
    (div_neg_of_neg_of_pos hsecond (pow_pos (Real.sqrt_pos.2 hv) 3))

/-- All analytical endpoints reduce to the two residual signs. -/
theorem existsUnique_root {z : ℝ}
    (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 8 / 25)
    (hleft : 0 ≤ residual z (b z)) (hright : residual z upper ≤ 0) :
    ∃! u : ℝ, u ∈ domain z ∧ residual z u = 0 := by
  have horder : b z ≤ upper := Real.sqrt_le_sqrt (by linarith)
  have hc : ContinuousOn (residual z) (domain z) :=
    fun u hu => (residual_hasDerivAt hz0 hz1 hu).continuousAt.continuousWithinAt
  obtain ⟨u, hu, heq⟩ := intermediate_value_Icc' horder hc ⟨hright, hleft⟩
  refine ⟨u, ⟨hu, heq⟩, ?_⟩
  intro y hy
  exact (residual_strictAntiOn hz0 hz1).injOn hy.1 hu (hy.2.trans heq.symm)


theorem at_quarter : residual (1 / 4) upper = 0 := by
  have hupper : upper ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hu : 0 < upper := Real.sqrt_pos.2 (by norm_num)
  have hb : b (1 / 4) = 1 / 2 := by
    unfold b
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num)]
  have hv : v upper = upper := by
    unfold v
    rw [hupper]
    norm_num [upper]
  have hd : d (1 / 4) upper = upper := by
    unfold d
    rw [hupper]
    norm_num [upper]
  have ha : (a (1 / 4)) ^ 2 = 3 / 4 := by
    unfold a
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  unfold residual
  rw [hb, hv, hd, ha]
  field_simp [hu.ne'] <;> ring

theorem at_slot_event {z : ℝ}
    (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 8 / 25) :
    residual z (b z) =
      2 * b z * (a z - z * (3 - 4 * z)) / Real.sqrt (1 - 4 * z ^ 2) -
        4 * a z * z + (a z - z) / a z := by
  have hb : (b z) ^ 2 = z := Real.sq_sqrt (by linarith)
  have ha : (a z) ^ 2 = 1 - z := Real.sq_sqrt (by linarith)
  have ha0 : 0 < a z := Real.sqrt_pos.2 (by linarith)
  have hv : v (b z) = a z := by simp [v, a, hb]
  have hd : d z (b z) = Real.sqrt (1 - 4 * z ^ 2) := by
    unfold d
    rw [hb]
    ring_nf
  have h1 : a z - b z * (3 - 4 * z) * b z = a z - z * (3 - 4 * z) := by
    linear_combination (-(3 - 4 * z)) * hb
  have h2 : 2 * (a z) ^ 2 + ((2 * a z - 1) * b z * b z - a z) / a z =
      (a z - z) / a z := by
    rw [show (2 * a z - 1) * b z * b z = (2 * a z - 1) * z by
      linear_combination (2 * a z - 1) * hb]
    field_simp [ha0.ne']
    linear_combination 2 * a z * ha
  unfold residual
  rw [hv, hd, h1, add_assoc, h2]


theorem reconstructed_normal {z u : ℝ}
    (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 8 / 25) (hu : u ∈ domain z) :
    let C := 2 * a z * b z * u + b z * d z u
    let S := 2 * z * u - a z * d z u
    a z * C + b z * S = 2 * b z * u ∧
      b z * C - a z * S = d z u ∧ C ^ 2 + S ^ 2 = 1 := by
  have ha : (a z) ^ 2 = 1 - z := Real.sq_sqrt (by linarith)
  have hb : (b z) ^ 2 = z := Real.sq_sqrt (by linarith)
  have hd : (d z u) ^ 2 = 1 - 4 * z * u ^ 2 :=
    Real.sq_sqrt (radicands_pos hz0 hz1 hu).1.le
  dsimp
  constructor
  · linear_combination (2 * b z * u) * ha
  constructor
  · linear_combination d z u * ha + (2 * a z * u + d z u) * hb
  · calc
      _ = ((2 * b z * u) ^ 2 + (d z u) ^ 2) * ((a z) ^ 2 + (b z) ^ 2) := by
        rw [show 2 * z * u = 2 * b z * b z * u by linear_combination (-2 * u) * hb]
        ring
      _ = 1 := by
        rw [ha, hb, hd, mul_pow, mul_pow, hb]
        ring

theorem atom_margins {z u : ℝ}
    (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 8 / 25) (hu : u ∈ domain z) :
    0 ≤ 2 * b z * v u - d z u ∧ 0 ≤ a z * u - b z * v u := by
  have hrad := radicands_pos hz0 hz1 hu
  have ha : (a z) ^ 2 = 1 - z := Real.sq_sqrt (by linarith)
  have hb : (b z) ^ 2 = z := Real.sq_sqrt (by linarith)
  have hd : (d z u) ^ 2 = 1 - 4 * z * u ^ 2 := Real.sq_sqrt hrad.1.le
  have hv : (v u) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hrad.2.le
  have hu0 : 0 ≤ u := (Real.sqrt_nonneg _).trans hu.1
  have hbu : 0 ≤ u ^ 2 - z := by
    rw [← hb]
    exact sub_nonneg.mpr ((sq_le_sq₀ (Real.sqrt_nonneg z) hu0).mpr hu.1)
  have h1 : (2 * b z * v u) ^ 2 - (d z u) ^ 2 = 4 * z - 1 := by
    rw [mul_pow, mul_pow, hb, hd, hv]
    ring
  have h2 : (a z * u) ^ 2 - (b z * v u) ^ 2 = u ^ 2 - z := by
    rw [mul_pow, mul_pow, ha, hb, hv]
    ring
  have ha0 : 0 ≤ a z := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b z := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v u := Real.sqrt_nonneg _
  constructor
  · apply sub_nonneg.mpr
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hb0) hv0)).mp
    change (d z u)^2 ≤ (2 * b z * v u)^2
    linarith only [h1, hz0]
  · apply sub_nonneg.mpr
    apply (sq_le_sq₀ (mul_nonneg hb0 hv0) (mul_nonneg ha0 hu0)).mp
    linarith only [h2, hbu]

end

end Bellman.SO2.S27.ScalarRoot
