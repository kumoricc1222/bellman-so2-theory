import Bellman.SO2.S26.Calibration
import Bellman.SO2.S26.Below30Gate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# S26 weight-vanishing event `zEvent` and monotonicity of `lam2` on `[6/25, 1/4]`

Proves that on `[6/25, 1/4] × [1/4, 3/8]`:
  `∂_z F > 0`, `∂_y F > 0`, `∂_z lam2 > 0`, `∂_y lam2 < 0`.
Consequently `yRoot` is strictly decreasing and continuous on `[6/25, 1/4]`,
and `z ↦ lam2 z (yRoot z)` is strictly increasing and continuous on `[6/25, 1/4]`,
with a unique zero `zEvent ∈ (24055292425199 / 10^14, 24055292425202 / 10^14)`.
-/

namespace Bellman.SO2.S26

open Set
open RationalInterval (Expression)
open RationalInterval.Expression

private lemma hasDerivAt_legA {z : ℝ} (hz1 : z < 1) :
    HasDerivAt legA (-1 / (2 * legA z)) z := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) z :=
    ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).congr_deriv (by ring)
  have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.ne'
  simpa [legA, div_eq_mul_inv] using h1.sqrt hne

private lemma hasDerivAt_legB {z : ℝ} (hz0 : 0 < z) :
    HasDerivAt legB (1 / (2 * legB z)) z := by
  have hne : z ≠ 0 := hz0.ne'
  simpa [legB, div_eq_mul_inv] using (hasDerivAt_id z).sqrt hne

/-! ### Derivative `Expression`s for `F` and `lam2` -/

private def halfExpr : Expression := Expression.const (1 / 2)
private def twoExpr : Expression := Expression.const 2

def legAzExpr : Expression :=
  Expression.div (Expression.const (-1)) (Expression.mul twoExpr S27.aExpr)

def legBzExpr : Expression :=
  Expression.div (Expression.const 1) (Expression.mul twoExpr S27.bExpr)

def dzExpr : Expression :=
  Expression.div (Expression.const 1) (Expression.mul twoExpr S27.aExpr)

def kzExpr : Expression :=
  Expression.div (Expression.const (-1)) S27.aExpr

def akzExpr : Expression :=
  Expression.add (Expression.mul legAzExpr s26kExpr) (Expression.mul S27.aExpr kzExpr)

def A0zExpr : Expression :=
  Expression.div
    (Expression.add
      (Expression.mul yExpr yExpr)
      (Expression.mul twoExpr (Expression.mul s26dExpr dzExpr)))
    (Expression.mul twoExpr A0Expr)

def A0yExpr : Expression :=
  Expression.div (Expression.mul S27.zExpr yExpr) A0Expr

def B0zExpr : Expression :=
  Expression.div
    (Expression.add
      (Expression.mul twoExpr
        (Expression.mul (Expression.sub yExpr akExpr) (Expression.sub (Expression.const 0) akzExpr)))
      (Expression.add
        (Expression.mul s26kExpr s26kExpr)
        (Expression.mul twoExpr (Expression.mul S27.zExpr (Expression.mul s26kExpr kzExpr)))))
    (Expression.mul twoExpr B0Expr)

def B0yExpr : Expression :=
  Expression.div (Expression.sub yExpr akExpr) B0Expr

def FzExpr : Expression :=
  Expression.add
    (Expression.div
      (Expression.sub
        (Expression.mul (Expression.mul twoExpr yExpr) A0Expr)
        (Expression.mul (Expression.mul twoExpr (Expression.mul S27.zExpr yExpr)) A0zExpr))
      (Expression.mul A0Expr A0Expr))
    (Expression.div
      (Expression.sub
        (Expression.mul (Expression.sub (Expression.const 0) akzExpr) B0Expr)
        (Expression.mul (Expression.sub yExpr akExpr) B0zExpr))
      (Expression.mul B0Expr B0Expr))

def FyExpr : Expression :=
  Expression.add
    (Expression.div
      (Expression.sub
        (Expression.mul (Expression.mul twoExpr S27.zExpr) A0Expr)
        (Expression.mul (Expression.mul twoExpr (Expression.mul S27.zExpr yExpr)) A0yExpr))
      (Expression.mul A0Expr A0Expr))
    (Expression.div
      (Expression.sub B0Expr (Expression.mul (Expression.sub yExpr akExpr) B0yExpr))
      (Expression.mul B0Expr B0Expr))

private def nuNumExpr : Expression :=
  Expression.sub
    (Expression.div (Expression.sub s26kExpr (Expression.mul S27.aExpr yExpr)) B0Expr)
    (Expression.div s26dExpr A0Expr)

private def nuNumZExpr : Expression :=
  Expression.sub
    (Expression.div
      (Expression.sub
        (Expression.mul (Expression.sub kzExpr (Expression.mul legAzExpr yExpr)) B0Expr)
        (Expression.mul (Expression.sub s26kExpr (Expression.mul S27.aExpr yExpr)) B0zExpr))
      (Expression.mul B0Expr B0Expr))
    (Expression.div
      (Expression.sub
        (Expression.mul dzExpr A0Expr)
        (Expression.mul s26dExpr A0zExpr))
      (Expression.mul A0Expr A0Expr))

private def nuNumYExpr : Expression :=
  Expression.sub
    (Expression.div
      (Expression.sub
        (Expression.mul (Expression.sub (Expression.const 0) S27.aExpr) B0Expr)
        (Expression.mul (Expression.sub s26kExpr (Expression.mul S27.aExpr yExpr)) B0yExpr))
      (Expression.mul B0Expr B0Expr))
    (Expression.div
      (Expression.sub
        (Expression.const 0)
        (Expression.mul s26dExpr A0yExpr))
      (Expression.mul A0Expr A0Expr))

def nuzExpr : Expression :=
  Expression.div
    (Expression.sub
      (Expression.mul nuNumZExpr S27.bExpr)
      (Expression.mul nuNumExpr legBzExpr))
    (Expression.mul S27.bExpr S27.bExpr)

def nuyExpr : Expression :=
  Expression.div nuNumYExpr S27.bExpr

private def etaNumExpr : Expression :=
  Expression.sub (Expression.mul S27.aExpr s26dExpr) (Expression.mul S27.zExpr yExpr)

private def etaDenExpr : Expression :=
  Expression.mul S27.bExpr A0Expr

private def etaNumZExpr : Expression :=
  Expression.sub
    (Expression.add (Expression.mul legAzExpr s26dExpr) (Expression.mul S27.aExpr dzExpr))
    yExpr

private def etaDenZExpr : Expression :=
  Expression.add (Expression.mul legBzExpr A0Expr) (Expression.mul S27.bExpr A0zExpr)

private def etaDenYExpr : Expression :=
  Expression.mul S27.bExpr A0yExpr

def etazExpr : Expression :=
  Expression.div
    (Expression.sub
      (Expression.mul etaNumZExpr etaDenExpr)
      (Expression.mul etaNumExpr etaDenZExpr))
    (Expression.mul etaDenExpr etaDenExpr)

def etayExpr : Expression :=
  Expression.div
    (Expression.sub
      (Expression.mul (Expression.sub (Expression.const 0) S27.zExpr) etaDenExpr)
      (Expression.mul etaNumExpr etaDenYExpr))
    (Expression.mul etaDenExpr etaDenExpr)

def lam2zExpr : Expression :=
  Expression.sub etazExpr
    (Expression.add (Expression.mul legAzExpr nuExpr) (Expression.mul S27.aExpr nuzExpr))

def lam2yExpr : Expression :=
  Expression.sub etayExpr (Expression.mul S27.aExpr nuyExpr)

private lemma aExpr_val (z y : ℝ) : S27.aExpr.value z y = legA z := by
  change (Expression.sqrt (Expression.sub (Expression.const 1) S27.zExpr)).value z y = legA z
  simp [S27.zExpr, Expression.value, legA]

private lemma bExpr_val (z y : ℝ) : S27.bExpr.value z y = legB z := by
  simp [S27.bExpr, S27.zExpr, Expression.value, legB]

private lemma dExpr_val (z y : ℝ) : s26dExpr.value z y = d z := by
  simp [s26dExpr, Expression.value, d, aExpr_val]

private lemma kExpr_val (z y : ℝ) : s26kExpr.value z y = k z := by
  simp [s26kExpr, Expression.value, k, aExpr_val]

private lemma akExpr_val' (z y : ℝ) : akExpr.value z y = legA z * k z := by
  simp [akExpr, Expression.value, aExpr_val, kExpr_val]

private lemma A0Expr_val' (z y : ℝ) : A0Expr.value z y = A0 z y := by
  simp [A0Expr, Expression.value, S27.zExpr, yExpr, A0, dExpr_val]; ring_nf

private lemma B0Expr_val' (z y : ℝ) : B0Expr.value z y = B0 z y := by
  simp [B0Expr, Expression.value, S27.zExpr, yExpr, B0, akExpr_val', kExpr_val]; ring_nf

private lemma hasDerivAt_d {z : ℝ} (hz1 : z < 1) :
    HasDerivAt d (dzExpr.value z y) z := by
  have h := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_legA hz1)
  refine h.congr_deriv ?_
  simp only [dzExpr, twoExpr, Expression.value, aExpr_val]
  push_cast; ring

private lemma hasDerivAt_k {z : ℝ} (hz1 : z < 1) :
    HasDerivAt k (kzExpr.value z y) z := by
  have h := ((hasDerivAt_const z (2 : ℝ)).mul (hasDerivAt_legA hz1)).sub (hasDerivAt_const z (1 : ℝ))
  have hv : kzExpr.value z y = 0 * legA z + 2 * (-1 / (2 * legA z)) - 0 := by
    simp [kzExpr, Expression.value, aExpr_val]; ring
  rw [hv]
  exact h

private lemma hasDerivAt_ak {z : ℝ} (hz1 : z < 1) :
    HasDerivAt (fun t => legA t * k t) (akzExpr.value z y) z := by
  have h := (hasDerivAt_legA hz1).mul (hasDerivAt_k (y := y) hz1)
  simpa [akzExpr, legAzExpr, twoExpr, Expression.value, aExpr_val, kExpr_val] using h

private lemma hasDerivAt_A0_z {z : ℝ} (hz0 : 0 < z) (hzlt1 : z < 1) (y : ℝ) :
    HasDerivAt (fun t => A0 t y) (A0zExpr.value z y) z := by
  have hz1 : z ≤ 1 := hzlt1.le
  have hrad : HasDerivAt (fun t => t * y ^ 2 + d t ^ 2)
      (1 * y ^ 2 + 2 * d z ^ (2 - 1) * dzExpr.value z y) z := by
    have h0 := ((hasDerivAt_id z).mul (hasDerivAt_const z (y ^ 2))).add
      ((hasDerivAt_d (y := y) hzlt1).pow 2)
    exact h0.congr_deriv (by simp)
  have hne : z * y ^ 2 + d z ^ 2 ≠ 0 := by
    have hA := A0_pos hz0 hz1 y
    unfold A0 at hA
    exact (Real.sqrt_pos.mp hA).ne'
  have hs := hrad.sqrt hne
  have hv : A0zExpr.value z y = (1 * y ^ 2 + 2 * d z ^ (2 - 1) * dzExpr.value z y) /
      (2 * Real.sqrt (z * y ^ 2 + d z ^ 2)) := by
    simp only [A0zExpr, twoExpr, yExpr, Expression.value, dExpr_val, A0Expr_val', A0]
    push_cast; ring
  rw [hv]
  exact hs

private lemma hasDerivAt_A0_y {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) (y : ℝ) :
    HasDerivAt (fun t => A0 z t) (A0yExpr.value z y) y := by
  have hrad : HasDerivAt (fun t => z * t ^ 2 + d z ^ 2)
      (z * (2 * y ^ (2 - 1) * 1) + 0) y := by
    have h0 := ((hasDerivAt_const y z).mul ((hasDerivAt_id y).pow 2)).add (hasDerivAt_const y (d z ^ 2))
    exact h0.congr_deriv (by simp)
  have hne : z * y ^ 2 + d z ^ 2 ≠ 0 := by
    have hA := A0_pos hz0 hz1 y
    unfold A0 at hA
    exact (Real.sqrt_pos.mp hA).ne'
  have hs := hrad.sqrt hne
  have hv : A0yExpr.value z y = (z * (2 * y ^ (2 - 1) * 1) + 0) /
      (2 * Real.sqrt (z * y ^ 2 + d z ^ 2)) := by
    simp only [A0yExpr, S27.zExpr, yExpr, Expression.value, A0Expr_val', A0]
    have hA : A0 z y ≠ 0 := (A0_pos hz0 hz1 y).ne'
    unfold A0 at hA
    field_simp [hA]; ring
  rw [hv]
  exact hs

private lemma hasDerivAt_B0_z {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (y : ℝ) :
    HasDerivAt (fun t => B0 t y) (B0zExpr.value z y) z := by
  have hzlt1 : z < 1 := by linarith only [hz1]
  have hsub : HasDerivAt (fun t => y - legA t * k t) (0 - akzExpr.value z y) z :=
    (hasDerivAt_const z y).sub (hasDerivAt_ak hzlt1)
  have hrad : HasDerivAt (fun t => (y - legA t * k t) ^ 2 + t * k t ^ 2)
      (2 * (y - legA z * k z) ^ (2 - 1) * (0 - akzExpr.value z y) +
        (1 * k z ^ 2 + z * (2 * k z ^ (2 - 1) * kzExpr.value z y))) z :=
    (hsub.pow 2).add ((hasDerivAt_id z).mul ((hasDerivAt_k (y := y) hzlt1).pow 2))
  have hne : (y - legA z * k z) ^ 2 + z * k z ^ 2 ≠ 0 := by
    have hB := B0_pos hz0 hz1 y
    unfold B0 at hB
    exact (Real.sqrt_pos.mp hB).ne'
  have hs := hrad.sqrt hne
  have hv : B0zExpr.value z y =
      (2 * (y - legA z * k z) ^ (2 - 1) * (0 - akzExpr.value z y) +
        (1 * k z ^ 2 + z * (2 * k z ^ (2 - 1) * kzExpr.value z y))) /
      (2 * Real.sqrt ((y - legA z * k z) ^ 2 + z * k z ^ 2)) := by
    simp only [B0zExpr, twoExpr, S27.zExpr, yExpr, Expression.value, akExpr_val', kExpr_val, B0Expr_val', B0]
    push_cast; ring
  rw [hv]
  exact hs

private lemma hasDerivAt_B0_y {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (y : ℝ) :
    HasDerivAt (fun t => B0 z t) (B0yExpr.value z y) y := by
  have hrad : HasDerivAt (fun t => (t - legA z * k z) ^ 2 + z * k z ^ 2)
      (2 * (y - legA z * k z) ^ (2 - 1) * (1 - 0) + 0) y :=
    (((hasDerivAt_id y).sub (hasDerivAt_const y _)).pow 2).add (hasDerivAt_const y _)
  have hne : (y - legA z * k z) ^ 2 + z * k z ^ 2 ≠ 0 := by
    have hB := B0_pos hz0 hz1 y
    unfold B0 at hB
    exact (Real.sqrt_pos.mp hB).ne'
  have hs := hrad.sqrt hne
  have hv : B0yExpr.value z y =
      (2 * (y - legA z * k z) ^ (2 - 1) * (1 - 0) + 0) /
      (2 * Real.sqrt ((y - legA z * k z) ^ 2 + z * k z ^ 2)) := by
    simp only [B0yExpr, yExpr, Expression.value, akExpr_val', B0Expr_val', B0]
    have hB : B0 z y ≠ 0 := (B0_pos hz0 hz1 y).ne'
    unfold B0 at hB
    field_simp [hB]; ring
  rw [hv]
  exact hs

private lemma hasDerivAt_F_z {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (y : ℝ) :
    HasDerivAt (fun t => F t y) (FzExpr.value z y) z := by
  have hzlt1 : z < 1 := by linarith only [hz1]
  have hA : A0 z y ≠ 0 := (A0_pos hz0 hzlt1.le y).ne'
  have hB : B0 z y ≠ 0 := (B0_pos hz0 hz1 y).ne'
  have hnum1 : HasDerivAt (fun t => 2 * t * y) (2 * 1 * y) z := by
    have h0 := ((hasDerivAt_const z (2 : ℝ)).mul (hasDerivAt_id z)).mul (hasDerivAt_const z y)
    exact h0.congr_deriv (by simp)
  have hterm1 := hnum1.div (hasDerivAt_A0_z hz0 hzlt1 y) hA
  have hnum2 : HasDerivAt (fun t => y - legA t * k t) (0 - akzExpr.value z y) z :=
    (hasDerivAt_const z y).sub (hasDerivAt_ak hzlt1)
  have hterm2 := hnum2.div (hasDerivAt_B0_z hz0 hz1 y) hB
  have hsum := hterm1.add hterm2
  have hv : FzExpr.value z y =
      ((2 * 1 * y * A0 z y - 2 * z * y * A0zExpr.value z y) / A0 z y ^ 2 +
        ((0 - akzExpr.value z y) * B0 z y - (y - legA z * k z) * B0zExpr.value z y) / B0 z y ^ 2) := by
    simp only [FzExpr, twoExpr, S27.zExpr, yExpr, Expression.value, A0Expr_val', B0Expr_val', akExpr_val']
    push_cast; ring
  rw [hv]
  exact hsum

private lemma hasDerivAt_F_y {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (y : ℝ) :
    HasDerivAt (fun t => F z t) (FyExpr.value z y) y := by
  have hzlt1 : z < 1 := by linarith only [hz1]
  have hA : A0 z y ≠ 0 := (A0_pos hz0 hzlt1.le y).ne'
  have hB : B0 z y ≠ 0 := (B0_pos hz0 hz1 y).ne'
  have hnum1 : HasDerivAt (fun t => 2 * z * t) (2 * z * 1) y := by
    have h0 := (hasDerivAt_const y (2 * z)).mul (hasDerivAt_id y)
    exact h0.congr_deriv (by simp)
  have hterm1 := hnum1.div (hasDerivAt_A0_y hz0 hzlt1.le y) hA
  have hnum2 : HasDerivAt (fun t => t - legA z * k z) (1 - 0) y :=
    (hasDerivAt_id y).sub (hasDerivAt_const y _)
  have hterm2 := hnum2.div (hasDerivAt_B0_y hz0 hz1 y) hB
  have hsum := hterm1.add hterm2
  have hv : FyExpr.value z y =
      ((2 * z * 1 * A0 z y - 2 * z * y * A0yExpr.value z y) / A0 z y ^ 2 +
        ((1 - 0) * B0 z y - (y - legA z * k z) * B0yExpr.value z y) / B0 z y ^ 2) := by
    simp only [FyExpr, twoExpr, S27.zExpr, yExpr, Expression.value, A0Expr_val', B0Expr_val', akExpr_val']
    push_cast; ring
  rw [hv]
  exact hsum

private lemma hasDerivAt_nu_z {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (y : ℝ) :
    HasDerivAt (fun t => nu t y) (nuzExpr.value z y) z := by
  have hzlt1 : z < 1 := by linarith only [hz1]
  have hA : A0 z y ≠ 0 := (A0_pos hz0 hzlt1.le y).ne'
  have hB : B0 z y ≠ 0 := (B0_pos hz0 hz1 y).ne'
  have hb : legB z ≠ 0 := (legB_pos hz0).ne'
  have hlegAz : HasDerivAt legA (legAzExpr.value z y) z := by
    simpa [legAzExpr, twoExpr, Expression.value, aExpr_val] using hasDerivAt_legA hzlt1
  have hlegBz : HasDerivAt legB (legBzExpr.value z y) z := by
    simpa [legBzExpr, twoExpr, Expression.value, bExpr_val] using hasDerivAt_legB hz0
  have h1 : HasDerivAt (fun t => (k t - legA t * y) / B0 t y)
      (((kzExpr.value z y - legAzExpr.value z y * y) * B0 z y -
        (k z - legA z * y) * B0zExpr.value z y) / B0 z y ^ 2) z := by
    have hnum := (hasDerivAt_k (y := y) hzlt1).sub (hlegAz.mul (hasDerivAt_const z y))
    simpa [mul_zero, add_zero] using hnum.div (hasDerivAt_B0_z hz0 hz1 y) hB
  have h2 : HasDerivAt (fun t => d t / A0 t y)
      ((dzExpr.value z y * A0 z y - d z * A0zExpr.value z y) / A0 z y ^ 2) z :=
    (hasDerivAt_d (y := y) hzlt1).div (hasDerivAt_A0_z hz0 hzlt1 y) hA
  have hnum := (h1.sub h2).div hlegBz hb
  have hv : nuzExpr.value z y =
      ((((kzExpr.value z y - legAzExpr.value z y * y) * B0 z y -
          (k z - legA z * y) * B0zExpr.value z y) / B0 z y ^ 2 -
        (dzExpr.value z y * A0 z y - d z * A0zExpr.value z y) / A0 z y ^ 2) * legB z -
        ((k z - legA z * y) / B0 z y - d z / A0 z y) * legBzExpr.value z y) / legB z ^ 2 := by
    simp only [nuzExpr, nuNumZExpr, nuNumExpr, yExpr, Expression.value,
      aExpr_val, bExpr_val, dExpr_val, kExpr_val, A0Expr_val', B0Expr_val']
    push_cast; ring
  rw [hv]
  exact hnum

private lemma hasDerivAt_nu_y {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (y : ℝ) :
    HasDerivAt (fun t => nu z t) (nuyExpr.value z y) y := by
  have hzlt1 : z < 1 := by linarith only [hz1]
  have hA : A0 z y ≠ 0 := (A0_pos hz0 hzlt1.le y).ne'
  have hB : B0 z y ≠ 0 := (B0_pos hz0 hz1 y).ne'
  have hb : legB z ≠ 0 := (legB_pos hz0).ne'
  have h1 : HasDerivAt (fun t => (k z - legA z * t) / B0 z t)
      (((0 - legA z * 1) * B0 z y - (k z - legA z * y) * B0yExpr.value z y) / B0 z y ^ 2) y := by
    have hnum := (hasDerivAt_const y (k z)).sub ((hasDerivAt_const y (legA z)).mul (hasDerivAt_id y))
    simpa using hnum.div (hasDerivAt_B0_y hz0 hz1 y) hB
  have h2 : HasDerivAt (fun t => d z / A0 z t)
      ((0 * A0 z y - d z * A0yExpr.value z y) / A0 z y ^ 2) y :=
    (hasDerivAt_const y (d z)).div (hasDerivAt_A0_y hz0 hzlt1.le y) hA
  have hnum := (h1.sub h2).div (hasDerivAt_const y (legB z)) hb
  have hv : nuyExpr.value z y =
      ((((0 - legA z * 1) * B0 z y - (k z - legA z * y) * B0yExpr.value z y) / B0 z y ^ 2 -
        (0 * A0 z y - d z * A0yExpr.value z y) / A0 z y ^ 2) * legB z -
        ((k z - legA z * y) / B0 z y - d z / A0 z y) * 0) / legB z ^ 2 := by
    simp only [nuyExpr, nuNumYExpr, yExpr, Expression.value,
      aExpr_val, bExpr_val, dExpr_val, kExpr_val, A0Expr_val', B0Expr_val']
    field_simp [hb]; ring
  rw [hv]
  exact hnum

private lemma hasDerivAt_eta_z {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (y : ℝ) :
    HasDerivAt (fun t => eta t y) (etazExpr.value z y) z := by
  have hzlt1 : z < 1 := by linarith only [hz1]
  have hA : A0 z y ≠ 0 := (A0_pos hz0 hzlt1.le y).ne'
  have hb : legB z ≠ 0 := (legB_pos hz0).ne'
  have hden : legB z * A0 z y ≠ 0 := mul_ne_zero hb hA
  have hlegAz : HasDerivAt legA (legAzExpr.value z y) z := by
    simpa [legAzExpr, twoExpr, Expression.value, aExpr_val] using hasDerivAt_legA hzlt1
  have hlegBz : HasDerivAt legB (legBzExpr.value z y) z := by
    simpa [legBzExpr, twoExpr, Expression.value, bExpr_val] using hasDerivAt_legB hz0
  have hnum : HasDerivAt (fun t => legA t * d t - t * y)
      (legAzExpr.value z y * d z + legA z * dzExpr.value z y - 1 * y) z := by
    have h0 := (hlegAz.mul (hasDerivAt_d (y := y) hzlt1)).sub ((hasDerivAt_id z).mul (hasDerivAt_const z y))
    exact h0.congr_deriv (by simp)
  have hdenD : HasDerivAt (fun t => legB t * A0 t y)
      (legBzExpr.value z y * A0 z y + legB z * A0zExpr.value z y) z :=
    hlegBz.mul (hasDerivAt_A0_z hz0 hzlt1 y)
  have hq := hnum.div hdenD hden
  have hv : etazExpr.value z y =
      ((legAzExpr.value z y * d z + legA z * dzExpr.value z y - 1 * y) * (legB z * A0 z y) -
        (legA z * d z - z * y) * (legBzExpr.value z y * A0 z y + legB z * A0zExpr.value z y)) /
      (legB z * A0 z y) ^ 2 := by
    simp only [etazExpr, etaNumZExpr, etaNumExpr, etaDenZExpr, etaDenExpr,
      S27.zExpr, yExpr, Expression.value, aExpr_val, bExpr_val, dExpr_val, A0Expr_val']
    push_cast; ring
  rw [hv]
  exact hq

private lemma hasDerivAt_eta_y {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (y : ℝ) :
    HasDerivAt (fun t => eta z t) (etayExpr.value z y) y := by
  have hzlt1 : z < 1 := by linarith only [hz1]
  have hA : A0 z y ≠ 0 := (A0_pos hz0 hzlt1.le y).ne'
  have hb : legB z ≠ 0 := (legB_pos hz0).ne'
  have hden : legB z * A0 z y ≠ 0 := mul_ne_zero hb hA
  have hnum : HasDerivAt (fun t => legA z * d z - z * t) (0 - z * 1) y := by
    have h0 := (hasDerivAt_const y (legA z * d z)).sub ((hasDerivAt_const y z).mul (hasDerivAt_id y))
    exact h0.congr_deriv (by simp)
  have hdenD : HasDerivAt (fun t => legB z * A0 z t) (0 * A0 z y + legB z * A0yExpr.value z y) y :=
    (hasDerivAt_const y (legB z)).mul (hasDerivAt_A0_y hz0 hzlt1.le y)
  have hq := hnum.div hdenD hden
  have hv : etayExpr.value z y =
      ((0 - z * 1) * (legB z * A0 z y) -
        (legA z * d z - z * y) * (0 * A0 z y + legB z * A0yExpr.value z y)) /
      (legB z * A0 z y) ^ 2 := by
    simp only [etayExpr, etaNumExpr, etaDenYExpr, etaDenExpr,
      S27.zExpr, yExpr, Expression.value, aExpr_val, bExpr_val, dExpr_val, A0Expr_val']
    push_cast; ring
  rw [hv]
  exact hq

private lemma hasDerivAt_lam2_z {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (y : ℝ) :
    HasDerivAt (fun t => lam2 t y) (lam2zExpr.value z y) z := by
  have hzlt1 : z < 1 := by linarith only [hz1]
  have hlegAz : HasDerivAt legA (legAzExpr.value z y) z := by
    simpa [legAzExpr, twoExpr, Expression.value, aExpr_val] using hasDerivAt_legA hzlt1
  have h := (hasDerivAt_eta_z hz0 hz1 y).sub (hlegAz.mul (hasDerivAt_nu_z hz0 hz1 y))
  have hnu : nuExpr.value z y = nu z y := by
    simp only [nuExpr, Expression.value, yExpr, s26kExpr, s26dExpr,
      A0Expr_val', B0Expr_val', aExpr_val, bExpr_val, nu, d, k]
    push_cast; ring
  have hv : lam2zExpr.value z y =
      etazExpr.value z y - (legAzExpr.value z y * nu z y + legA z * nuzExpr.value z y) := by
    simp only [lam2zExpr, Expression.value, aExpr_val, hnu]
  rw [hv]
  exact h

private lemma hasDerivAt_lam2_y {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (y : ℝ) :
    HasDerivAt (fun t => lam2 z t) (lam2yExpr.value z y) y := by
  have h := (hasDerivAt_eta_y hz0 hz1 y).sub ((hasDerivAt_const y (legA z)).mul (hasDerivAt_nu_y hz0 hz1 y))
  have hv : lam2yExpr.value z y = etayExpr.value z y - (0 * nu z y + legA z * nuyExpr.value z y) := by
    simp only [lam2yExpr, Expression.value, aExpr_val]; ring
  rw [hv]
  exact h

/-! ### Grid check for uniform partial signs on `[6/25, 1/4] × [1/4, 3/8]` -/

def boxCheck2D : ℕ → RationalInterval → RationalInterval → Bool
  | 0, Z, Y =>
      FzExpr.gridLo Z Y 0 &&
      FyExpr.gridLo Z Y 0 &&
      lam2zExpr.gridLo Z Y 0 &&
      lam2yExpr.gridHi Z Y 0
  | n + 1, Z, Y =>
      let zm := (Z.lo + Z.hi) / 2
      let ym := (Y.lo + Y.hi) / 2
      boxCheck2D n ⟨Z.lo, zm⟩ ⟨Y.lo, ym⟩ &&
      boxCheck2D n ⟨Z.lo, zm⟩ ⟨ym, Y.hi⟩ &&
      boxCheck2D n ⟨zm, Z.hi⟩ ⟨Y.lo, ym⟩ &&
      boxCheck2D n ⟨zm, Z.hi⟩ ⟨ym, Y.hi⟩

private lemma boxCheck2D_sound {n : ℕ} {Z Y : RationalInterval}
    (hc : boxCheck2D n Z Y = true) {z y : ℝ} (hz : Z.Contains z) (hy : Y.Contains y) :
    0 < FzExpr.value z y ∧ 0 < FyExpr.value z y ∧
      0 < lam2zExpr.value z y ∧ lam2yExpr.value z y < 0 := by
  induction n generalizing Z Y with
  | zero =>
    simp only [boxCheck2D, Bool.and_eq_true] at hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using lt_of_gridLo hz hy hc.1.1.1
    · simpa using lt_of_gridLo hz hy hc.1.1.2
    · simpa using lt_of_gridLo hz hy hc.1.2
    · simpa using lt_of_gridHi hz hy hc.2
  | succ n ih =>
    simp only [boxCheck2D, Bool.and_eq_true] at hc
    set zm := (Z.lo + Z.hi) / 2
    set ym := (Y.lo + Y.hi) / 2
    rcases le_total z (zm : ℝ) with hz1 | hz2 <;> rcases le_total y (ym : ℝ) with hy1 | hy2
    · exact ih hc.1.1.1 ⟨hz.1, hz1⟩ ⟨hy.1, hy1⟩
    · exact ih hc.1.1.2 ⟨hz.1, hz1⟩ ⟨hy2, hy.2⟩
    · exact ih hc.1.2 ⟨hz2, hz.2⟩ ⟨hy.1, hy1⟩
    · exact ih hc.2 ⟨hz2, hz.2⟩ ⟨hy2, hy.2⟩

private theorem s26_partials_checked :
    boxCheck2D 3 ⟨6 / 25, 1 / 4⟩ ⟨1 / 4, 3 / 8⟩ = true := by
  decide +kernel

private lemma partials_on_slab {z y : ℝ}
    (hz : z ∈ Icc (6 / 25 : ℝ) (1 / 4)) (hy : y ∈ Icc (1 / 4 : ℝ) (3 / 8)) :
    0 < FzExpr.value z y ∧ 0 < FyExpr.value z y ∧
      0 < lam2zExpr.value z y ∧ lam2yExpr.value z y < 0 := by
  apply boxCheck2D_sound s26_partials_checked
  · simpa [RationalInterval.Contains] using hz
  · simpa [RationalInterval.Contains] using hy

theorem yRoot_strictAntiOn : StrictAntiOn yRoot (Icc (6 / 25 : ℝ) (1 / 4)) := by
  intro z1 hz1 z2 hz2 hlt
  have hz1_fifth : 1 / 5 ≤ z1 := by linarith only [hz1.1]
  have hz2_fifth : 1 / 5 ≤ z2 := by linarith only [hz2.1]
  have hy1 := yRoot_mem_slab hz1_fifth hz1.2
  have hy2 := yRoot_mem_slab hz2_fifth hz2.2
  have hF_z : F z1 (yRoot z1) < F z2 (yRoot z1) := by
    have hc : ContinuousOn (fun t => F t (yRoot z1)) (Icc z1 z2) := fun t ht =>
      (hasDerivAt_F_z (by linarith [hz1.1, ht.1]) (by linarith [hz2.2, ht.2]) _).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Ioo z1 z2, HasDerivAt (fun s => F s (yRoot z1)) (FzExpr.value t (yRoot z1)) t :=
      fun t ht => hasDerivAt_F_z (by linarith [hz1.1, ht.1]) (by linarith [hz2.2, ht.2]) _
    obtain ⟨c, hcIoo, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => F t (yRoot z1)) _ hlt hc hd
    have hpos : 0 < FzExpr.value c (yRoot z1) :=
      (partials_on_slab ⟨by linarith [hz1.1, hcIoo.1], by linarith [hz2.2, hcIoo.2]⟩ hy1).1
    have hdiv : 0 < (F z2 (yRoot z1) - F z1 (yRoot z1)) / (z2 - z1) := hslope ▸ hpos
    have hsub : 0 < F z2 (yRoot z1) - F z1 (yRoot z1) :=
      (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hdiv
    linarith only [hsub]
  have hspec1 := (yRoot_spec (by linarith only [hz1.1]) (by linarith only [hz1.2])).2
  have hspec2 := (yRoot_spec (by linarith only [hz2.1]) (by linarith only [hz2.2])).2
  have hF_lt : F z2 (yRoot z2) < F z2 (yRoot z1) := by linarith only [hF_z, hspec1, hspec2]
  exact (F_strictMono (by linarith only [hz2.1]) (by linarith only [hz2.2])).lt_iff_lt.mp hF_lt

theorem lam2_strictMonoOn :
    StrictMonoOn (fun z => lam2 z (yRoot z)) (Icc (6 / 25 : ℝ) (1 / 4)) := by
  intro z1 hz1 z2 hz2 hlt
  have hy1 := yRoot_mem_slab (by linarith only [hz1.1]) hz1.2
  have hy2 := yRoot_mem_slab (by linarith only [hz2.1]) hz2.2
  have hy_lt : yRoot z2 < yRoot z1 := yRoot_strictAntiOn hz1 hz2 hlt
  -- Step 1: lam2 z1 (yRoot z1) < lam2 z2 (yRoot z1)
  have h1 : lam2 z1 (yRoot z1) < lam2 z2 (yRoot z1) := by
    have hc : ContinuousOn (fun t => lam2 t (yRoot z1)) (Icc z1 z2) := fun t ht =>
      (hasDerivAt_lam2_z (by linarith only [hz1.1, ht.1]) (by linarith only [hz2.2, ht.2]) _).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Ioo z1 z2, HasDerivAt (fun s => lam2 s (yRoot z1)) (lam2zExpr.value t (yRoot z1)) t :=
      fun t ht => hasDerivAt_lam2_z (by linarith only [hz1.1, ht.1]) (by linarith only [hz2.2, ht.2]) _
    obtain ⟨c, hcIoo, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => lam2 t (yRoot z1)) _ hlt hc hd
    have hpos : 0 < lam2zExpr.value c (yRoot z1) :=
      (partials_on_slab ⟨by linarith only [hz1.1, hcIoo.1], by linarith only [hz2.2, hcIoo.2]⟩ hy1).2.2.1
    have hdiv : 0 < (lam2 z2 (yRoot z1) - lam2 z1 (yRoot z1)) / (z2 - z1) := hslope ▸ hpos
    linarith only [(div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hdiv]
  -- Step 2: lam2 z2 (yRoot z1) < lam2 z2 (yRoot z2)
  have h2 : lam2 z2 (yRoot z1) < lam2 z2 (yRoot z2) := by
    have hc : ContinuousOn (fun t => lam2 z2 t) (Icc (yRoot z2) (yRoot z1)) := fun t _ =>
      (hasDerivAt_lam2_y (by linarith only [hz2.1]) (by linarith only [hz2.2]) t).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Ioo (yRoot z2) (yRoot z1), HasDerivAt (fun s => lam2 z2 s) (lam2yExpr.value z2 t) t :=
      fun t _ => hasDerivAt_lam2_y (by linarith only [hz2.1]) (by linarith only [hz2.2]) t
    obtain ⟨c, hcIoo, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => lam2 z2 t) _ hy_lt hc hd
    have hneg : lam2yExpr.value z2 c < 0 :=
      (partials_on_slab hz2 ⟨by linarith only [hy2.1, hcIoo.1], by linarith only [hy1.2, hcIoo.2]⟩).2.2.2
    have hdiv : (lam2 z2 (yRoot z1) - lam2 z2 (yRoot z2)) / (yRoot z1 - yRoot z2) < 0 := hslope ▸ hneg
    linarith only [(div_neg_iff.mp hdiv).elim (fun h => absurd h.2 (sub_pos.mpr hy_lt).not_lt) (fun h => h.1)]
  exact h1.trans h2

theorem continuousOn_yRoot : ContinuousOn yRoot (Icc (6 / 25 : ℝ) (1 / 4)) := by
  intro z0 hz0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hz0_pos : 0 < z0 := by linarith only [hz0.1]
  have hz0_lt : z0 < 3 / 4 := by linarith only [hz0.2]
  set y0 := yRoot z0
  have hspec0 : F z0 y0 = 0 := (yRoot_spec hz0_pos hz0_lt).2
  have hF_lo : F z0 (y0 - ε / 2) < 0 := by
    rw [← hspec0]
    exact F_strictMono hz0_pos hz0_lt (by linarith only [hε])
  have hF_hi : 0 < F z0 (y0 + ε / 2) := by
    rw [← hspec0]
    exact F_strictMono hz0_pos hz0_lt (by linarith only [hε])
  have hc_lo : ContinuousAt (fun t => F t (y0 - ε / 2)) z0 :=
    (hasDerivAt_F_z hz0_pos hz0_lt _).continuousAt
  have hc_hi : ContinuousAt (fun t => F t (y0 + ε / 2)) z0 :=
    (hasDerivAt_F_z hz0_pos hz0_lt _).continuousAt
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp hc_lo (-(F z0 (y0 - ε / 2))) (by linarith only [hF_lo])
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp hc_hi (F z0 (y0 + ε / 2)) hF_hi
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
  intro z hz hdist
  have hFz_lo : F z (y0 - ε / 2) < 0 := by
    have := (abs_lt.mp (h1 (lt_of_lt_of_le hdist (min_le_left _ _)))).2
    linarith only [this]
  have hFz_hi : 0 < F z (y0 + ε / 2) := by
    have := (abs_lt.mp (h2 (lt_of_lt_of_le hdist (min_le_right _ _)))).1
    linarith only [this]
  have hz_pos : 0 < z := by linarith only [hz.1]
  have hz_lt : z < 3 / 4 := by linarith only [hz.2]
  have hspec := (yRoot_spec hz_pos hz_lt).2
  have hm := F_strictMono hz_pos hz_lt
  have hyl : y0 - ε / 2 < yRoot z := hm.lt_iff_lt.mp (by rw [hspec]; exact hFz_lo)
  have hyr : yRoot z < y0 + ε / 2 := hm.lt_iff_lt.mp (by rw [hspec]; exact hFz_hi)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hyl, hyr, hε]

theorem continuousOn_lam2_yRoot :
    ContinuousOn (fun z => lam2 z (yRoot z)) (Icc (6 / 25 : ℝ) (1 / 4)) := by
  have hA_cont : ContinuousOn legA (Icc (6 / 25 : ℝ) (1 / 4)) :=
    (continuousOn_const.sub continuousOn_id).sqrt
  have hB_cont : ContinuousOn legB (Icc (6 / 25 : ℝ) (1 / 4)) :=
    continuousOn_id.sqrt
  have hd_cont : ContinuousOn d (Icc (6 / 25 : ℝ) (1 / 4)) :=
    continuousOn_const.sub hA_cont
  have hk_cont : ContinuousOn k (Icc (6 / 25 : ℝ) (1 / 4)) :=
    (continuousOn_const.mul hA_cont).sub continuousOn_const
  have hA0_cont : ContinuousOn (fun z => A0 z (yRoot z)) (Icc (6 / 25 : ℝ) (1 / 4)) :=
    ((continuousOn_id.mul (continuousOn_yRoot.pow 2)).add (hd_cont.pow 2)).sqrt
  have hB0_cont : ContinuousOn (fun z => B0 z (yRoot z)) (Icc (6 / 25 : ℝ) (1 / 4)) :=
    (((continuousOn_yRoot.sub (hA_cont.mul hk_cont)).pow 2).add
      (continuousOn_id.mul (hk_cont.pow 2))).sqrt
  have heta : ContinuousOn (fun z => eta z (yRoot z)) (Icc (6 / 25 : ℝ) (1 / 4)) := by
    refine ContinuousOn.div ((hA_cont.mul hd_cont).sub (continuousOn_id.mul continuousOn_yRoot))
      (hB_cont.mul hA0_cont) ?_
    intro z hz
    exact mul_ne_zero (legB_pos (by linarith only [hz.1])).ne'
      (A0_pos (by linarith only [hz.1]) (by linarith only [hz.2]) _).ne'
  have hnu : ContinuousOn (fun z => nu z (yRoot z)) (Icc (6 / 25 : ℝ) (1 / 4)) := by
    refine ContinuousOn.div (ContinuousOn.sub ?_ ?_) hB_cont ?_
    · refine ContinuousOn.div (hk_cont.sub (hA_cont.mul continuousOn_yRoot)) hB0_cont ?_
      intro z hz; exact (B0_pos (by linarith only [hz.1]) (by linarith only [hz.2]) _).ne'
    · refine ContinuousOn.div hd_cont hA0_cont ?_
      intro z hz; exact (A0_pos (by linarith only [hz.1]) (by linarith only [hz.2]) _).ne'
    · intro z hz; exact (legB_pos (by linarith only [hz.1])).ne'
  exact heta.sub (hA_cont.mul hnu)

/-! ### Exact `10^18`-scaled integer interval witness for `zEvent` -/

def zEventLo : ℚ := 24055292425199 / 10 ^ 14
def zEventHi : ℚ := 24055292425202 / 10 ^ 14

private structure Iv18 where
  lo : ℤ
  hi : ℤ
  deriving Repr

private def scale18 : ℤ := 1000000000000000000

private lemma scale18_pos : 0 < scale18 := by decide
private lemma scale18_real_pos : (0 : ℝ) < scale18 := by exact_mod_cast scale18_pos

private def Iv18.Contains (I : Iv18) (x : ℝ) : Prop :=
  (I.lo : ℝ) / scale18 ≤ x ∧ x ≤ (I.hi : ℝ) / scale18

private def Iv18.pt (n : ℤ) : Iv18 := ⟨n, n⟩

private lemma Iv18.pt_contains (n : ℤ) : (Iv18.pt n).Contains ((n : ℝ) / scale18) :=
  ⟨le_rfl, le_rfl⟩

private def Iv18.add (I J : Iv18) : Iv18 := ⟨I.lo + J.lo, I.hi + J.hi⟩
private def Iv18.sub (I J : Iv18) : Iv18 := ⟨I.lo - J.hi, I.hi - J.lo⟩

private lemma Iv18.add_contains {I J : Iv18} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.add J).Contains (x + y) := by
  simp only [Contains, add, Int.cast_add, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

private lemma Iv18.sub_contains {I J : Iv18} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.sub J).Contains (x - y) := by
  simp only [Contains, sub, Int.cast_sub, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private lemma floor_div18_le (a : ℤ) : ((a / scale18 : ℤ) : ℝ) ≤ (a : ℝ) / scale18 := by
  apply (le_div_iff₀ scale18_real_pos).2
  exact_mod_cast Int.ediv_mul_le a scale18_pos.ne'

private lemma le_ceil_div18 (a : ℤ) : (a : ℝ) / scale18 ≤ ((-((-a) / scale18) : ℤ) : ℝ) := by
  have h := neg_le_neg (floor_div18_le (-a))
  push_cast at h ⊢
  simpa only [neg_div, neg_neg] using h

private def Iv18.minProd (I J : Iv18) : ℤ :=
  min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))

private def Iv18.maxProd (I J : Iv18) : ℤ :=
  max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))

private def Iv18.mul (I J : Iv18) : Iv18 :=
  ⟨Iv18.minProd I J / scale18, -((-Iv18.maxProd I J) / scale18)⟩

private lemma Iv18.mul_contains {I J : Iv18} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.mul J).Contains (x * y) := by
  let R1 : RationalInterval := ⟨(I.lo : ℚ) / scale18, (I.hi : ℚ) / scale18⟩
  let R2 : RationalInterval := ⟨(J.lo : ℚ) / scale18, (J.hi : ℚ) / scale18⟩
  have hR1 : R1.Contains x := by simpa [R1, RationalInterval.Contains] using hx
  have hR2 : R2.Contains y := by simpa [R2, RationalInterval.Contains] using hy
  have hK := RationalInterval.mul_contains hR1 hR2
  have hmin : ((R1.mul R2).lo : ℝ) = (Iv18.minProd I J : ℤ) / (scale18 : ℝ) ^ 2 := by
    simp only [R1, R2, RationalInterval.mul, Iv18.minProd, Rat.cast_min, Rat.cast_mul,
      Rat.cast_div, Rat.cast_intCast, Int.cast_min, Int.cast_mul, div_mul_div_comm, ← pow_two]
    push_cast
    simp only [min_div_div_right (sq_nonneg (scale18 : ℝ))]
  have hmax : ((R1.mul R2).hi : ℝ) = (Iv18.maxProd I J : ℤ) / (scale18 : ℝ) ^ 2 := by
    simp only [R1, R2, RationalInterval.mul, Iv18.maxProd, Rat.cast_max, Rat.cast_mul,
      Rat.cast_div, Rat.cast_intCast, Int.cast_max, Int.cast_mul, div_mul_div_comm, ← pow_two]
    push_cast
    simp only [max_div_div_right (sq_nonneg (scale18 : ℝ))]
  have hl := div_le_div_of_nonneg_right (floor_div18_le (Iv18.minProd I J)) scale18_real_pos.le
  have hh := div_le_div_of_nonneg_right (le_ceil_div18 (Iv18.maxProd I J)) scale18_real_pos.le
  rw [div_div, ← pow_two, ← hmin] at hl
  rw [div_div, ← pow_two, ← hmax] at hh
  show (I.mul J).Contains (x * y)
  unfold Contains mul
  push_cast at hh ⊢
  exact ⟨hl.trans hK.1, hK.2.trans hh⟩

private def Iv18.inv (I : Iv18) : Iv18 :=
  ⟨scale18 ^ 2 / I.hi, -((-scale18 ^ 2) / I.lo)⟩

private lemma Iv18.inv_contains {I : Iv18} {x : ℝ}
    (hx : I.Contains x) (hI : 0 < I.lo) : I.inv.Contains x⁻¹ := by
  have hp : 0 < (I.lo : ℝ) / scale18 := div_pos (by exact_mod_cast hI) scale18_real_pos
  have hxpos := hp.trans_le hx.1
  have hhpos := hxpos.trans_le hx.2
  have hhh : (0 : ℝ) < (I.hi : ℝ) := by
    simpa only [zero_mul] using (lt_div_iff₀ scale18_real_pos).mp hhpos
  have hih : 0 < I.hi := by exact_mod_cast hhh
  have hn (b : ℤ) (hb : b ≠ 0) :
      (((scale18 ^ 2 : ℤ) : ℝ) / (b : ℝ)) / scale18 = ((b : ℝ) / scale18)⁻¹ := by
    push_cast
    field_simp [scale18_real_pos.ne', show (b : ℝ) ≠ 0 by exact_mod_cast hb]
    ring
  have h₁ := div_le_div_of_nonneg_right (floor_div18_le (scale18 ^ 2 / I.hi)) scale18_real_pos.le
  -- wait: direct from floor_div_le (scale18^2) I.hi:
  have h1 : (((scale18 ^ 2 / I.hi : ℤ) : ℝ)) / scale18 ≤ ((I.hi : ℝ) / scale18)⁻¹ := by
    have hf : ((scale18 ^ 2 / I.hi : ℤ) : ℝ) * (I.hi : ℝ) ≤ ((scale18 * scale18 : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_mul_le (scale18 * scale18) hih.ne'
    have hf' : ((scale18 ^ 2 / I.hi : ℤ) : ℝ) ≤ ((scale18 * scale18 : ℤ) : ℝ) / (I.hi : ℝ) :=
      (le_div_iff₀ (by exact_mod_cast hih)).2 hf
    have hn' : (((scale18 * scale18 : ℤ) : ℝ) / (I.hi : ℝ)) / scale18 = ((I.hi : ℝ) / scale18)⁻¹ := by
      simpa [pow_two] using hn I.hi hih.ne'
    exact (div_le_div_of_nonneg_right hf' scale18_real_pos.le).trans hn'.le
  have h2 : ((I.lo : ℝ) / scale18)⁻¹ ≤ ((-((-scale18 ^ 2) / I.lo) : ℤ) : ℝ) / scale18 := by
    have hc : ((scale18 * scale18 : ℤ) : ℝ) / (I.lo : ℝ) ≤ ((-((-scale18 ^ 2) / I.lo) : ℤ) : ℝ) := by
      have hf : (((-(scale18 * scale18)) / I.lo : ℤ) : ℝ) * (I.lo : ℝ) ≤ ((-(scale18 * scale18) : ℤ) : ℝ) := by
        exact_mod_cast Int.ediv_mul_le (-(scale18 * scale18)) hI.ne'
      have hf' : (((-(scale18 * scale18)) / I.lo : ℤ) : ℝ) ≤ ((-(scale18 * scale18) : ℤ) : ℝ) / (I.lo : ℝ) :=
        (le_div_iff₀ (by exact_mod_cast hI)).2 hf
      have hneg := neg_le_neg hf'
      push_cast at hneg ⊢
      simpa only [pow_two, neg_div, neg_neg] using hneg
    have hn' : (((scale18 * scale18 : ℤ) : ℝ) / (I.lo : ℝ)) / scale18 = ((I.lo : ℝ) / scale18)⁻¹ := by
      simpa [pow_two] using hn I.lo hI.ne'
    exact hn'.symm.le.trans (div_le_div_of_nonneg_right hc scale18_real_pos.le)
  exact ⟨h1.trans ((inv_le_inv₀ hhpos hxpos).2 hx.2),
    ((inv_le_inv₀ hxpos hp).2 hx.1).trans h2⟩

private def Iv18.div (I J : Iv18) : Iv18 := I.mul J.inv

private lemma Iv18.div_contains {I J : Iv18} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) (hJ : 0 < J.lo) :
    (I.div J).Contains (x / y) := by
  simpa only [div_eq_mul_inv] using Iv18.mul_contains hx (Iv18.inv_contains hy hJ)

private def Iv18.sqrtCheck (I R : Iv18) : Bool :=
  decide (0 ≤ R.lo ∧ R.lo ^ 2 ≤ I.lo * scale18 ∧ 0 ≤ R.hi ∧ I.hi * scale18 ≤ R.hi ^ 2)

private lemma Iv18.sqrt_contains {I R : Iv18} {x : ℝ}
    (hx : I.Contains x) (hc : Iv18.sqrtCheck I R = true) :
    R.Contains (Real.sqrt x) := by
  have h := of_decide_eq_true hc
  have hlo : (0 : ℝ) ≤ R.lo := by exact_mod_cast h.1
  have hhi : (0 : ℝ) ≤ R.hi := by exact_mod_cast h.2.2.1
  have hs1 : (R.lo : ℝ) ^ 2 ≤ (I.lo : ℝ) * scale18 := by exact_mod_cast h.2.1
  have hs2 : (I.hi : ℝ) * scale18 ≤ (R.hi : ℝ) ^ 2 := by exact_mod_cast h.2.2.2
  have hax : (I.lo : ℝ) / scale18 ≤ x := hx.1
  have hbx : x ≤ (I.hi : ℝ) / scale18 := hx.2
  have hax' : (I.lo : ℝ) ≤ x * scale18 := (div_le_iff₀ scale18_real_pos).mp hax
  have hbx' : x * scale18 ≤ (I.hi : ℝ) := (le_div_iff₀ scale18_real_pos).mp hbx
  have hxs : 0 ≤ x * scale18 * scale18 :=
    (sq_nonneg (R.lo : ℝ)).trans (hs1.trans (mul_le_mul_of_nonneg_right hax' scale18_real_pos.le))
  have hnon : 0 ≤ x :=
    nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hxs scale18_real_pos) scale18_real_pos
  constructor
  · change (R.lo : ℝ) / scale18 ≤ Real.sqrt x
    apply (div_le_iff₀ scale18_real_pos).2
    apply (sq_le_sq₀ (by exact_mod_cast h.1) (mul_nonneg (Real.sqrt_nonneg _) scale18_real_pos.le)).mp
    rw [mul_pow, Real.sq_sqrt hnon]
    nlinarith [hax', hs1, scale18_real_pos]
  · change Real.sqrt x ≤ (R.hi : ℝ) / scale18
    apply (le_div_iff₀ scale18_real_pos).2
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) scale18_real_pos.le) (by exact_mod_cast h.2.2.1)).mp
    rw [mul_pow, Real.sq_sqrt hnon]
    nlinarith [hbx', hs2, scale18_real_pos]

private def FBox18 (Z Y A_iv A0_iv B0_iv : Iv18) : Iv18 :=
  let two := Iv18.pt (2 * scale18)
  let one := Iv18.pt scale18
  let k_iv := (two.mul A_iv).sub one
  let ak_iv := A_iv.mul k_iv
  ((two.mul Z).mul Y).div A0_iv |>.add ((Y.sub ak_iv).div B0_iv)

private lemma FBox18_contains {z y : ℝ} {Z Y A_iv A0_iv B0_iv : Iv18}
    (hz : Z.Contains z) (hy : Y.Contains y) (ha : A_iv.Contains (legA z))
    (hA0 : A0_iv.Contains (A0 z y)) (hB0 : B0_iv.Contains (B0 z y))
    (hA0pos : 0 < A0_iv.lo) (hB0pos : 0 < B0_iv.lo) :
    (FBox18 Z Y A_iv A0_iv B0_iv).Contains (F z y) := by
  unfold F FBox18 k
  have h1 : (Iv18.pt scale18).Contains (1 : ℝ) := by
    simpa [Iv18.Contains, Iv18.pt, scale18_real_pos.ne'] using (le_refl (1 : ℝ))
  have h2 : (Iv18.pt (2 * scale18)).Contains (2 : ℝ) := by
    have : ((2 * scale18 : ℤ) : ℝ) / scale18 = 2 := by
      push_cast; field_simp [scale18_real_pos.ne']
    exact ⟨this.le, this.ge⟩
  have hk := Iv18.sub_contains (Iv18.mul_contains h2 ha) h1
  have hak := Iv18.mul_contains ha hk
  exact Iv18.add_contains
    (Iv18.div_contains (Iv18.mul_contains (Iv18.mul_contains h2 hz) hy) hA0 hA0pos)
    (Iv18.div_contains (Iv18.sub_contains hy hak) hB0 hB0pos)

private def lam2Box18 (Z Y A_iv B_iv A0_iv B0_iv : Iv18) : Iv18 :=
  let one := Iv18.pt scale18
  let two := Iv18.pt (2 * scale18)
  let d_iv := one.sub A_iv
  let k_iv := (two.mul A_iv).sub one
  let nu_iv := ((k_iv.sub (A_iv.mul Y)).div B0_iv |>.sub (d_iv.div A0_iv)).div B_iv
  let eta_iv := ((A_iv.mul d_iv).sub (Z.mul Y)).div (B_iv.mul A0_iv)
  eta_iv.sub (A_iv.mul nu_iv)

private lemma lam2Box18_contains {z y : ℝ} {Z Y A_iv B_iv A0_iv B0_iv : Iv18}
    (hz : Z.Contains z) (hy : Y.Contains y) (ha : A_iv.Contains (legA z)) (hb : B_iv.Contains (legB z))
    (hA0 : A0_iv.Contains (A0 z y)) (hB0 : B0_iv.Contains (B0 z y))
    (hbpos : 0 < B_iv.lo) (hA0pos : 0 < A0_iv.lo) (hB0pos : 0 < B0_iv.lo)
    (hbA0pos : 0 < (B_iv.mul A0_iv).lo) :
    (lam2Box18 Z Y A_iv B_iv A0_iv B0_iv).Contains (lam2 z y) := by
  unfold lam2 eta nu d k lam2Box18
  have h1 : (Iv18.pt scale18).Contains (1 : ℝ) := by
    simpa [Iv18.Contains, Iv18.pt, scale18_real_pos.ne'] using (le_refl (1 : ℝ))
  have h2 : (Iv18.pt (2 * scale18)).Contains (2 : ℝ) := by
    have : ((2 * scale18 : ℤ) : ℝ) / scale18 = 2 := by
      push_cast; field_simp [scale18_real_pos.ne']
    exact ⟨this.le, this.ge⟩
  have hd := Iv18.sub_contains h1 ha
  have hk := Iv18.sub_contains (Iv18.mul_contains h2 ha) h1
  have hnu := Iv18.div_contains
    (Iv18.sub_contains
      (Iv18.div_contains (Iv18.sub_contains hk (Iv18.mul_contains ha hy)) hB0 hB0pos)
      (Iv18.div_contains hd hA0 hA0pos))
    hb hbpos
  have heta := Iv18.div_contains
    (Iv18.sub_contains (Iv18.mul_contains ha hd) (Iv18.mul_contains hz hy))
    (Iv18.mul_contains hb hA0) hbA0pos
  exact Iv18.sub_contains heta (Iv18.mul_contains ha hnu)

private def eventWitness18 (z18 yLo18 yHi18 : ℤ) (A_iv B_iv A0_iv B0_iv : Iv18)
    (wantNeg : Bool) : Bool :=
  let Z := Iv18.pt z18
  let Y : Iv18 := ⟨yLo18, yHi18⟩
  let one := Iv18.pt scale18
  let two := Iv18.pt (2 * scale18)
  let d_iv := one.sub A_iv
  let k_iv := (two.mul A_iv).sub one
  let ak_iv := A_iv.mul k_iv
  let A0rad := (Z.mul (Y.mul Y)).add (d_iv.mul d_iv)
  let B0rad := ((Y.sub ak_iv).mul (Y.sub ak_iv)).add (Z.mul (k_iv.mul k_iv))
  let oneMinusZ := one.sub Z
  decide (yLo18 ≤ yHi18) &&
  Iv18.sqrtCheck oneMinusZ A_iv &&
  Iv18.sqrtCheck Z B_iv &&
  decide (0 < A0_iv.lo) && Iv18.sqrtCheck A0rad A0_iv &&
  decide (0 < B0_iv.lo) && Iv18.sqrtCheck B0rad B0_iv &&
  decide (0 < B_iv.lo ∧ 0 < (B_iv.mul A0_iv).lo) &&
  decide ((FBox18 Z (Iv18.pt yLo18) A_iv A0_iv B0_iv).hi < 0) &&
  decide (0 < (FBox18 Z (Iv18.pt yHi18) A_iv A0_iv B0_iv).lo) &&
  let L := lam2Box18 Z Y A_iv B_iv A0_iv B0_iv
  if wantNeg then decide (L.hi < 0) else decide (0 < L.lo)

private lemma eventWitness18_sound {zQ : ℚ} {z18 yLo18 yHi18 : ℤ}
    {A_iv B_iv A0_iv B0_iv : Iv18} {wantNeg : Bool}
    (hz0 : (0 : ℝ) < zQ) (hz1 : (zQ : ℝ) < 3 / 4)
    (hzEq : (zQ : ℝ) = (z18 : ℝ) / scale18)
    (hc : eventWitness18 z18 yLo18 yHi18 A_iv B_iv A0_iv B0_iv wantNeg = true) :
    (if wantNeg then lam2 (zQ : ℝ) (yRoot zQ) < 0 else 0 < lam2 (zQ : ℝ) (yRoot zQ)) := by
  simp only [eventWitness18, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hyLH, hcA⟩, hcB⟩, hA0pos⟩, hcA0⟩, hB0pos⟩, hcB0⟩, hpos⟩, hFlo⟩, hFhi⟩, hL⟩ := hc
  have hyLH' : yLo18 ≤ yHi18 := of_decide_eq_true hyLH
  have hA0lo : 0 < A0_iv.lo := of_decide_eq_true hA0pos
  have hB0lo : 0 < B0_iv.lo := of_decide_eq_true hB0pos
  have ⟨hBpos, hBA0pos⟩ := of_decide_eq_true hpos
  have hzC : (Iv18.pt z18).Contains (zQ : ℝ) := by rw [hzEq]; exact Iv18.pt_contains z18
  have h1 : (Iv18.pt scale18).Contains (1 : ℝ) := by
    simpa [Iv18.Contains, Iv18.pt, scale18_real_pos.ne'] using (le_refl (1 : ℝ))
  have h2 : (Iv18.pt (2 * scale18)).Contains (2 : ℝ) := by
    have : ((2 * scale18 : ℤ) : ℝ) / scale18 = 2 := by
      push_cast; field_simp [scale18_real_pos.ne']
    exact ⟨this.le, this.ge⟩
  have ha : A_iv.Contains (legA zQ) :=
    Iv18.sqrt_contains (Iv18.sub_contains h1 hzC) hcA
  have hb : B_iv.Contains (legB zQ) :=
    Iv18.sqrt_contains hzC hcB
  have hAB0 : ∀ {y : ℝ}, (⟨yLo18, yHi18⟩ : Iv18).Contains y →
      A0_iv.Contains (A0 zQ y) ∧ B0_iv.Contains (B0 zQ y) := by
    intro y hy
    have hd := Iv18.sub_contains h1 ha
    have hk := Iv18.sub_contains (Iv18.mul_contains h2 ha) h1
    have hak := Iv18.mul_contains ha hk
    have hA0rad : (((Iv18.pt z18).mul ((⟨yLo18, yHi18⟩ : Iv18).mul ⟨yLo18, yHi18⟩)).add
        ((Iv18.pt scale18 |>.sub A_iv).mul (Iv18.pt scale18 |>.sub A_iv))).Contains
        (↑zQ * y ^ 2 + d ↑zQ ^ 2) := by
      simpa only [← pow_two, d] using
        Iv18.add_contains (Iv18.mul_contains hzC (Iv18.mul_contains hy hy)) (Iv18.mul_contains hd hd)
    have hB0rad : ((((⟨yLo18, yHi18⟩ : Iv18).sub (A_iv.mul (((Iv18.pt (2 * scale18)).mul A_iv).sub (Iv18.pt scale18)))).mul
        ((⟨yLo18, yHi18⟩ : Iv18).sub (A_iv.mul (((Iv18.pt (2 * scale18)).mul A_iv).sub (Iv18.pt scale18))))).add
        ((Iv18.pt z18).mul ((((Iv18.pt (2 * scale18)).mul A_iv).sub (Iv18.pt scale18)).mul
          (((Iv18.pt (2 * scale18)).mul A_iv).sub (Iv18.pt scale18))))).Contains
        ((y - legA ↑zQ * k ↑zQ) ^ 2 + ↑zQ * k ↑zQ ^ 2) := by
      simpa only [← pow_two, k] using
        Iv18.add_contains
          (Iv18.mul_contains (Iv18.sub_contains hy hak) (Iv18.sub_contains hy hak))
          (Iv18.mul_contains hzC (Iv18.mul_contains hk hk))
    exact ⟨Iv18.sqrt_contains hA0rad hcA0, Iv18.sqrt_contains hB0rad hcB0⟩
  have hyLH_real : (yLo18 : ℝ) / scale18 ≤ (yHi18 : ℝ) / scale18 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hyLH') scale18_real_pos.le
  have ⟨hA0_lo, hB0_lo⟩ := hAB0 (y := (yLo18 : ℝ) / scale18) ⟨le_rfl, hyLH_real⟩
  have ⟨hA0_hi, hB0_hi⟩ := hAB0 (y := (yHi18 : ℝ) / scale18) ⟨hyLH_real, le_rfl⟩
  have hFlo_lt : F zQ ((yLo18 : ℝ) / scale18) < 0 := by
    have hI := FBox18_contains hzC (Iv18.pt_contains yLo18) ha hA0_lo hB0_lo hA0lo hB0lo
    have hneg : ((FBox18 (Iv18.pt z18) (Iv18.pt yLo18) A_iv A0_iv B0_iv).hi : ℝ) < 0 := by
      exact_mod_cast of_decide_eq_true hFlo
    exact lt_of_le_of_lt hI.2 (div_neg_of_neg_of_pos hneg scale18_real_pos)
  have hFhi_gt : 0 < F zQ ((yHi18 : ℝ) / scale18) := by
    have hI := FBox18_contains hzC (Iv18.pt_contains yHi18) ha hA0_hi hB0_hi hA0lo hB0lo
    have hpos' : (0 : ℝ) < (FBox18 (Iv18.pt z18) (Iv18.pt yHi18) A_iv A0_iv B0_iv).lo := by
      exact_mod_cast of_decide_eq_true hFhi
    exact lt_of_lt_of_le (div_pos hpos' scale18_real_pos) hI.1
  have hyRoot_mem : (⟨yLo18, yHi18⟩ : Iv18).Contains (yRoot zQ) := by
    have hspec := (yRoot_spec hz0 hz1).2
    have hm := F_strictMono hz0 hz1
    exact ⟨hm.le_iff_le.mp (by rw [hspec]; exact hFlo_lt.le),
           hm.le_iff_le.mp (by rw [hspec]; exact hFhi_gt.le)⟩
  have ⟨hA0_r, hB0_r⟩ := hAB0 hyRoot_mem
  have hL_mem := lam2Box18_contains hzC hyRoot_mem ha hb hA0_r hB0_r hBpos hA0lo hB0lo hBA0pos
  cases wantNeg
  · simp only [Bool.false_eq_true, ↓reduceIte] at hL ⊢
    have hpos' : (0 : ℝ) < (lam2Box18 (Iv18.pt z18) ⟨yLo18, yHi18⟩ A_iv B_iv A0_iv B0_iv).lo := by
      exact_mod_cast of_decide_eq_true hL
    exact lt_of_lt_of_le (div_pos hpos' scale18_real_pos) hL_mem.1
  · simp only [↓reduceIte] at hL ⊢
    have hneg' : ((lam2Box18 (Iv18.pt z18) ⟨yLo18, yHi18⟩ A_iv B_iv A0_iv B0_iv).hi : ℝ) < 0 := by
      exact_mod_cast of_decide_eq_true hL
    exact lt_of_le_of_lt hL_mem.2 (div_neg_of_neg_of_pos hneg' scale18_real_pos)

private theorem lam2_eventLo_check :
    eventWitness18 240552924251990000 277166380518219009 277166380518220120
      ⟨871462607200108156, 871462607200108157⟩
      ⟨490461949851351873, 490461949851351874⟩
      ⟨187086681116572395, 187086681116572796⟩
      ⟨519486824808424749, 519486824808425547⟩
      true = true := by
  decide +kernel

private theorem lam2_eventHi_check :
    eventWitness18 240552924252020000 277166380518188256 277166380518189367
      ⟨871462607200090943, 871462607200090944⟩
      ⟨490461949851382456, 490461949851382457⟩
      ⟨187086681116579421, 187086681116579823⟩
      ⟨519486824808420265, 519486824808421063⟩
      false = true := by
  decide +kernel

private lemma lam2_eventLo_neg : lam2 (zEventLo : ℝ) (yRoot zEventLo) < 0 :=
  eventWitness18_sound (by norm_num [zEventLo]) (by norm_num [zEventLo])
    (by norm_num [zEventLo, scale18]) lam2_eventLo_check

private lemma lam2_eventHi_pos : 0 < lam2 (zEventHi : ℝ) (yRoot zEventHi) :=
  eventWitness18_sound (by norm_num [zEventHi]) (by norm_num [zEventHi])
    (by norm_num [zEventHi, scale18]) lam2_eventHi_check

private theorem zEvent_exists :
    ∃ z ∈ Ioo (zEventLo : ℝ) zEventHi, lam2 z (yRoot z) = 0 := by
  have hle : (zEventLo : ℝ) ≤ zEventHi := by norm_num [zEventLo, zEventHi]
  have hsub : Icc (zEventLo : ℝ) zEventHi ⊆ Icc (6 / 25 : ℝ) (1 / 4) := by
    intro z hz
    exact ⟨by linarith only [hz.1, show (6 / 25 : ℝ) ≤ zEventLo by norm_num [zEventLo]],
      by linarith only [hz.2, show (zEventHi : ℝ) ≤ 1 / 4 by norm_num [zEventHi]]⟩
  have hc : ContinuousOn (fun z => lam2 z (yRoot z)) (Icc (zEventLo : ℝ) zEventHi) :=
    continuousOn_lam2_yRoot.mono hsub
  have hivt := intermediate_value_Icc hle hc
  have h0 : (0 : ℝ) ∈ Icc (lam2 zEventLo (yRoot zEventLo)) (lam2 zEventHi (yRoot zEventHi)) :=
    ⟨lam2_eventLo_neg.le, lam2_eventHi_pos.le⟩
  obtain ⟨z, hzIcc, hz0⟩ := hivt h0
  have hz_ne_lo : z ≠ zEventLo := by
    rintro rfl
    linarith only [hz0, lam2_eventLo_neg]
  have hz_ne_hi : z ≠ zEventHi := by
    rintro rfl
    linarith only [hz0, lam2_eventHi_pos]
  exact ⟨z, ⟨lt_of_le_of_ne hzIcc.1 hz_ne_lo.symm, lt_of_le_of_ne hzIcc.2 hz_ne_hi⟩, hz0⟩

noncomputable def zEvent : ℝ := Classical.choose zEvent_exists

theorem zEvent_spec : zEvent ∈ Ioo (zEventLo : ℝ) zEventHi ∧ lam2 zEvent (yRoot zEvent) = 0 :=
  Classical.choose_spec zEvent_exists

theorem zEvent_mem_slab : zEvent ∈ Icc (6 / 25 : ℝ) (1 / 4) := by
  have h := zEvent_spec.1
  exact ⟨by linarith only [h.1, show (6 / 25 : ℝ) ≤ zEventLo by norm_num [zEventLo]],
    by linarith only [h.2, show (zEventHi : ℝ) ≤ 1 / 4 by norm_num [zEventHi]]⟩

theorem lam2_nonpos_below {z : ℝ} (hz0 : 6 / 25 ≤ z) (hz1 : z ≤ zEvent) :
    lam2 z (yRoot z) ≤ 0 := by
  have hzIcc : z ∈ Icc (6 / 25 : ℝ) (1 / 4) := ⟨hz0, hz1.trans zEvent_mem_slab.2⟩
  rcases eq_or_lt_of_le hz1 with rfl | hlt
  · exact zEvent_spec.2.le
  · exact (lam2_strictMonoOn hzIcc zEvent_mem_slab hlt).le.trans zEvent_spec.2.le

theorem lam2_nonneg_above {z : ℝ} (hz0 : zEvent ≤ z) (hz1 : z ≤ 1 / 4) :
    0 ≤ lam2 z (yRoot z) := by
  have hzIcc : z ∈ Icc (6 / 25 : ℝ) (1 / 4) := ⟨zEvent_mem_slab.1.trans hz0, hz1⟩
  rcases eq_or_lt_of_le hz0 with rfl | hlt
  · exact zEvent_spec.2.ge
  · exact zEvent_spec.2.ge.trans (lam2_strictMonoOn zEvent_mem_slab hzIcc hlt).le

end Bellman.SO2.S26
