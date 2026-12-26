import Bellman.RightPilot.Columns
import Bellman.SO2.RationalInterval

open Bellman.SO2
noncomputable section
namespace Bellman.RightPilot.Large
open RationalInterval

/-- Polynomial expressions in the five real coordinates z, a, b, c, s. -/
inductive Expr where
  | var : Fin 5 → Expr
  | num : ℚ → Expr
  | add : Expr → Expr → Expr
  | neg : Expr → Expr
  | mul : Expr → Expr → Expr
deriving Inhabited

namespace Expr
def eval (v : Fin 5 → ℝ) : Expr → ℝ
  | .var i => v i
  | .num q => q
  | .add a b => eval v a + eval v b
  | .neg a => -eval v a
  | .mul a b => eval v a * eval v b

def bound (B : Fin 5 → RationalInterval) : Expr → RationalInterval
  | .var i => B i
  | .num q => RationalInterval.point q
  | .add a b => (bound B a).add (bound B b)
  | .neg a => (bound B a).neg
  | .mul a b => (bound B a).mul (bound B b)

theorem sound (B : Fin 5 → RationalInterval) (v : Fin 5 → ℝ)
    (h : ∀ i, (B i).Contains (v i)) (e : Expr) :
    (bound B e).Contains (eval v e) := by
  induction e with
  | var i => exact h i
  | num q => exact RationalInterval.point_contains q
  | add a b ia ib => exact RationalInterval.add_contains ia ib
  | neg a ia => exact RationalInterval.neg_contains ia
  | mul a b ia ib => exact RationalInterval.mul_contains ia ib
end Expr

/-- A pair of expressions for real and imaginary coordinates. -/
abbrev Pair := Expr × Expr
def minus (u : Pair) : Pair := (.neg u.1, .neg u.2)
def pzero : Pair := (.num 0, .num 0)
def pick3 (m i j k : ℕ) (u v t : Pair) : Pair :=
  if m.testBit i then
    if m.testBit j then (if m.testBit k then pzero else minus t)
    else (if m.testBit k then minus v else u)
  else
    if m.testBit j then (if m.testBit k then minus u else v)
    else (if m.testBit k then t else pzero)
def pick2 (m i j : ℕ) (u : Pair) : Pair :=
  if m.testBit i then (if m.testBit j then pzero else u)
  else (if m.testBit j then minus u else pzero)

def exprs (m : ℕ) : Fin 5 → Pair :=
  let z := Expr.var 0
  let a := Expr.var 1
  let b := Expr.var 2
  let c := Expr.var 3
  let s := Expr.var 4
  let ac := Expr.mul a c
  let bs := Expr.mul b s
  let as' := Expr.mul a s
  let bc := Expr.mul b c
  let ab := Expr.mul a b
  ![pick3 m 0 9 4 (.num 1, .num 0) (.neg (.add (.num 1) (.neg z)), .neg ab) (.neg z, ab),
    pick3 m 13 3 8 (.add ac bs, .add as' (.neg bc)) (.neg bs, bc) (.neg ac, .neg as'),
    pick3 m 0 10 5 (a, .num 0) (.num 0, .neg b) (.neg a,b),
    pick2 m 14 0 (.num 1, .num 0), pick2 m 7 8 (.neg c, .neg s)]

def component (w : Fin 5 → ℚ) (m : ℕ) (imag : Bool) : Expr :=
  (List.finRange 5).foldr (fun i e =>
    .add (.mul (.num (w i)) (if imag then (exprs m i).2 else (exprs m i).1)) e) (.num 0)

def squareBound (B : Fin 5 → RationalInterval) (w : Fin 5 → ℚ) (m : ℕ) : ℚ :=
  let x := (component w m false).bound B
  let y := (component w m true).bound B
  ((x.mul x).add (y.mul y)).hi

def pointVal (v : Fin 5 → ℝ) (p : Pair) : ℂ :=
  ⟨p.1.eval v, p.2.eval v⟩

theorem component_bound (B : Fin 5 → RationalInterval) (v : Fin 5 → ℝ)
    (h : ∀ i, (B i).Contains (v i)) (w : Fin 5 → ℚ) (m : ℕ) (q : ℚ)
    (hq : squareBound B w m ≤ q) :
    ((component w m false).eval v)^2 + ((component w m true).eval v)^2 ≤ (q : ℝ) := by
  have a := Expr.sound B v h (component w m false)
  have b := Expr.sound B v h (component w m true)
  have c := RationalInterval.add_contains (RationalInterval.mul_contains a a)
    (RationalInterval.mul_contains b b)
  have hh : ((((component w m false).bound B).mul ((component w m false).bound B)).add
    (((component w m true).bound B).mul ((component w m true).bound B))).hi ≤ q := hq
  have hh' : ((((((component w m false).bound B).mul ((component w m false).bound B)).add
    (((component w m true).bound B).mul ((component w m true).bound B))).hi) : ℝ) ≤ q := by
    exact_mod_cast hh
  simpa only [pow_two] using c.2.trans hh'

def vars (z σ : ℝ) : Fin 5 → ℝ := ![z, legA z, legB z, Real.cos σ, Real.sin σ]

private theorem pv_minus (v : Fin 5 → ℝ) (p : Pair) :
    pointVal v (minus p) = -pointVal v p := by
  apply Complex.ext <;> rfl

private theorem pv_zero (v : Fin 5 → ℝ) : pointVal v pzero = 0 := by
  apply Complex.ext <;> norm_num [pointVal, pzero, Expr.eval]

private theorem pv_pick3 (v : Fin 5 → ℝ) (m i j k : ℕ) (a b c : Pair) :
    pointVal v (pick3 m i j k a b c) =
      Bellman.RightPilot.pick3 m i j k (pointVal v a) (pointVal v b) (pointVal v c) := by
  unfold pick3 Bellman.RightPilot.pick3
  split_ifs <;> simp only [pv_zero, pv_minus]

private theorem pv_pick2 (v : Fin 5 → ℝ) (m i j : ℕ) (a : Pair) :
    pointVal v (pick2 m i j a) = Bellman.RightPilot.pick2 m i j (pointVal v a) := by
  unfold pick2 Bellman.RightPilot.pick2
  split_ifs <;> simp only [pv_zero, pv_minus]

set_option maxHeartbeats 0 in
theorem exprs_correct (z σ : ℝ) (m : ℕ) (i : Fin 5) :
    pointVal (vars z σ) (exprs m i) = columns z σ m i := by
  fin_cases i <;>
    simp only [exprs, columns, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ] <;>
    simp only [pick3, pick2, Bellman.RightPilot.pick3, Bellman.RightPilot.pick2] <;>
    split_ifs <;> apply Complex.ext <;>
    simp [pointVal, vars, Expr.eval, legA, legB, pzero, minus] <;> ring

theorem component_correct (z σ : ℝ) (w : Fin 5 → ℚ) (m : ℕ) :
    ((component w m false).eval (vars z σ)) =
      (∑ i : Fin 5, (w i : ℝ) • columns z σ m i).re ∧
    ((component w m true).eval (vars z σ)) =
      (∑ i : Fin 5, (w i : ℝ) • columns z σ m i).im := by
  have h (i : Fin 5) := exprs_correct z σ m i
  have hr (i : Fin 5) := congrArg Complex.re (h i)
  have hi (i : Fin 5) := congrArg Complex.im (h i)
  simp only [pointVal] at hr hi
  constructor <;>
    simp [component, List.finRange_succ, Expr.eval, Fin.sum_univ_succ,
      Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      ← hr, ← hi] <;> ring

theorem norm_bound (z σ : ℝ) (B : Fin 5 → RationalInterval)
    (h : ∀ i, (B i).Contains (vars z σ i)) (w : Fin 5 → ℚ) (m : ℕ)
    (q : ℚ) (hq : squareBound B w m ≤ q) (hq' : q ≤ 1) :
    ‖∑ i : Fin 5, (w i : ℝ) • columns z σ m i‖ ≤ 1 := by
  have hh := component_bound B (vars z σ) h w m q hq
  rw [(component_correct z σ w m).1, (component_correct z σ w m).2] at hh
  have hq'' : (q : ℝ) ≤ 1 := by exact_mod_cast hq'
  have hs := hh.trans hq''
  have he : ‖∑ i : Fin 5, (w i : ℝ) • columns z σ m i‖ ^ 2 =
      (∑ i : Fin 5, (w i : ℝ) • columns z σ m i).re ^ 2 +
      (∑ i : Fin 5, (w i : ℝ) • columns z σ m i).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith only [hs, he, norm_nonneg (∑ i : Fin 5, (w i : ℝ) • columns z σ m i)]

end Bellman.RightPilot.Large
