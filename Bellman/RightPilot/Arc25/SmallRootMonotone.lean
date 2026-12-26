import Bellman.RightPilot.Coarse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Set Bellman.SO2 Bellman.SO2.S26
open Bellman.SO2.RationalInterval (Expression)
open Bellman.SO2.RationalInterval.Expression
namespace Bellman.RightPilot.Arc25.SmallRootMonotone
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

def B0zExpr : Expression :=
  Expression.div
    (Expression.add
      (Expression.mul twoExpr
        (Expression.mul (Expression.sub yExpr akExpr) (Expression.sub (Expression.const 0) akzExpr)))
      (Expression.add
        (Expression.mul s26kExpr s26kExpr)
        (Expression.mul twoExpr (Expression.mul S27.zExpr (Expression.mul s26kExpr kzExpr)))))
    (Expression.mul twoExpr B0Expr)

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

private def fzCheck : ℕ → RationalInterval → RationalInterval → Bool
  | 0, Z, Y => FzExpr.gridLo Z Y 0
  | n+1, Z, Y =>
    let zm := (Z.lo+Z.hi)/2
    let ym := (Y.lo+Y.hi)/2
    fzCheck n ⟨Z.lo,zm⟩ ⟨Y.lo,ym⟩ &&
    fzCheck n ⟨Z.lo,zm⟩ ⟨ym,Y.hi⟩ &&
    fzCheck n ⟨zm,Z.hi⟩ ⟨Y.lo,ym⟩ &&
    fzCheck n ⟨zm,Z.hi⟩ ⟨ym,Y.hi⟩

private theorem fzCheck_sound {n : ℕ} {Z Y : RationalInterval}
    (hc : fzCheck n Z Y = true) {z y : ℝ} (hz : Z.Contains z) (hy : Y.Contains y) :
    0 < FzExpr.value z y := by
  induction n generalizing Z Y with
  | zero => simpa using lt_of_gridLo hz hy hc
  | succ n ih =>
    simp only [fzCheck, Bool.and_eq_true] at hc
    set zm := (Z.lo+Z.hi)/2
    set ym := (Y.lo+Y.hi)/2
    rcases le_total z (zm : ℝ) with hz1 | hz2 <;> rcases le_total y (ym : ℝ) with hy1 | hy2
    · exact ih hc.1.1.1 ⟨hz.1,hz1⟩ ⟨hy.1,hy1⟩
    · exact ih hc.1.1.2 ⟨hz.1,hz1⟩ ⟨hy2,hy.2⟩
    · exact ih hc.1.2 ⟨hz2,hz.2⟩ ⟨hy.1,hy1⟩
    · exact ih hc.2 ⟨hz2,hz.2⟩ ⟨hy2,hy.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem fz_checked :
    fzCheck 3 ⟨237/1000,1/4⟩ ⟨1/4,3/8⟩ = true := by
  decide +kernel

private theorem fz_pos {z y : ℝ} (hz : z ∈ Icc (237/1000 : ℝ) (1/4))
    (hy : y ∈ Icc (1/4 : ℝ) (3/8)) : 0 < FzExpr.value z y := by
  apply fzCheck_sound fz_checked
  · simpa [RationalInterval.Contains] using hz
  · simpa [RationalInterval.Contains] using hy
theorem yRoot_strictAntiOn : StrictAntiOn yRoot (Icc (237 / 1000 : ℝ) (1 / 4)) := by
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
      (fz_pos ⟨by linarith [hz1.1, hcIoo.1], by linarith [hz2.2, hcIoo.2]⟩ hy1)
    have hdiv : 0 < (F z2 (yRoot z1) - F z1 (yRoot z1)) / (z2 - z1) := hslope ▸ hpos
    have hsub : 0 < F z2 (yRoot z1) - F z1 (yRoot z1) :=
      (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hdiv
    linarith only [hsub]
  have hspec1 := (yRoot_spec (by linarith only [hz1.1]) (by linarith only [hz1.2])).2
  have hspec2 := (yRoot_spec (by linarith only [hz2.1]) (by linarith only [hz2.2])).2
  have hF_lt : F z2 (yRoot z2) < F z2 (yRoot z1) := by linarith only [hF_z, hspec1, hspec2]
  exact (F_strictMono (by linarith only [hz2.1]) (by linarith only [hz2.2])).lt_iff_lt.mp hF_lt

end Bellman.RightPilot.Arc25.SmallRootMonotone

