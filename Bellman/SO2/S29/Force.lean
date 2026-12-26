import Mathlib.Data.List.Permutation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact S29 force inequalities

This file checks the algebraic part of the S29 lower-bound certificate.
Its hypotheses on the symbolic visit order are supplied by the geometric
reduction in the Bellman proof. It uses Lean 4.19.0 and mathlib v4.19.0.
-/

namespace Bellman.SO2.S29

inductive Mark where
  | T | p | q | M | r | s | F
  deriving DecidableEq

open Mark

def cycle : List Mark := [T, p, q, M, r, s, F]

def cyclicEdges : List (Mark × Mark) :=
  cycle.zip (cycle.drop 1 ++ cycle.take 1)

/-- Count changes of membership as one goes around the cycle. -/
def suffixChanges (suffix : List Mark) : ℕ :=
  (cyclicEdges.filter (fun (x, y) => suffix.contains x != suffix.contains y)).length

def allowed (order : List Mark) : Bool :=
  decide (order.idxOf F < order.idxOf M ∧ order.idxOf M < order.idxOf T) &&
    (List.range 6).all (fun i => suffixChanges (order.drop (i + 1)) == 2)

def orders : List (List Mark) := cycle.permutations'.filter allowed

theorem mem_orders {order : List Mark} :
    order ∈ orders ↔ order.Perm cycle ∧ allowed order = true := by
  simp [orders, List.mem_permutations']

theorem orders_nodup : orders.Nodup := by
  have hc : cycle.Nodup := by decide
  have hp := (List.permutations_perm_permutations' cycle).nodup (List.nodup_permutations cycle hc)
  exact hp.filter allowed

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem order_count : orders.length = 16 := by decide +kernel

structure Affine where
  constant : ℤ
  slope : ℤ
  deriving DecidableEq

def Affine.eval (f : Affine) (w : ℝ) : ℝ := f.constant + f.slope * w

def Affine.add (f g : Affine) : Affine := ⟨f.constant + g.constant, f.slope + g.slope⟩

def Affine.sub (f g : Affine) : Affine := ⟨f.constant - g.constant, f.slope - g.slope⟩

def six : Affine := ⟨6, 0⟩

def zeroAffine : Affine := ⟨0, 0⟩

/-- The two weights (6t, 6c), written as affine functions of w = 4z - 1. -/
def weights (order : List Mark) : Affine × Affine :=
  if order.take 2 == [r, s] || order.take 2 == [s, r] then
    (⟨3, 1⟩, ⟨3, -1⟩)
  else if order.idxOf T < order.idxOf q then
    (⟨6, -2⟩, ⟨3, -1⟩)
  else
    (⟨6, 0⟩, ⟨3, 0⟩)

noncomputable def weightsAt (order : List Mark) (z : ℝ) : ℝ × ℝ :=
  let f := weights order
  (f.1.eval (4 * z - 1) / 6, f.2.eval (4 * z - 1) / 6)

theorem weight_bounds (order : List Mark) {z : ℝ}
    (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 1 / 2) :
    let (t, c) := weightsAt order z
    0 ≤ c ∧ c ≤ t ∧ t ≤ 1 := by
  unfold weightsAt weights
  split_ifs <;> dsimp [Affine.eval] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith only [hz0, hz1]

def force (t c : Affine) : Mark → Affine × Affine
  | T => (c.sub t, c.sub t)
  | p => (t.sub six, zeroAffine)
  | q => (zeroAffine, t)
  | M => (six.sub t, six.sub t)
  | r => (t, zeroAffine)
  | s => (zeroAffine, t.sub six)
  | F => (zeroAffine.sub c, zeroAffine.sub c)

def prefixForceUsing (tc : Affine × Affine) (order : List Mark) (k : ℕ) : Affine × Affine :=
  (order.take k).foldl
    (fun (x, y) mark =>
      let (dx, dy) := force tc.1 tc.2 mark
      (x.add dx, y.add dy))
    (zeroAffine, zeroAffine)

def prefixForce (order : List Mark) (k : ℕ) : Affine × Affine :=
  prefixForceUsing (weights order) order k

structure Cubic where
  g0 : ℤ
  g1 : ℤ
  g2 : ℤ
  g3 : ℤ

def Cubic.eval (g : Cubic) (w : ℝ) : ℝ :=
  g.g0 + g.g1 * w + g.g2 * w ^ 2 + g.g3 * w ^ 3

def Cubic.b0 (g : Cubic) : ℤ := 3 * g.g0
def Cubic.b1 (g : Cubic) : ℤ := 3 * g.g0 + g.g1
def Cubic.b2 (g : Cubic) : ℤ := 3 * g.g0 + 2 * g.g1 + g.g2
def Cubic.b3 (g : Cubic) : ℤ := 3 * (g.g0 + g.g1 + g.g2 + g.g3)

def Cubic.bernsteinNonnegative (g : Cubic) : Prop :=
  0 ≤ g.b0 ∧ 0 ≤ g.b1 ∧ 0 ≤ g.b2 ∧ 0 ≤ g.b3

theorem Cubic.nonnegative_on_unit {g : Cubic} (h : g.bernsteinNonnegative)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : 0 ≤ g.eval w := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hb0 : 0 ≤ (g.b0 : ℝ) := by exact_mod_cast h0
  have hb1 : 0 ≤ (g.b1 : ℝ) := by exact_mod_cast h1
  have hb2 : 0 ≤ (g.b2 : ℝ) := by exact_mod_cast h2
  have hb3 : 0 ≤ (g.b3 : ℝ) := by exact_mod_cast h3
  have hn : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hscaled : 0 ≤ 3 * g.eval w := by
    calc
      0 ≤ (g.b0 : ℝ) * (1 - w)^3
          + 3 * (g.b1 : ℝ) * w * (1 - w)^2
          + 3 * (g.b2 : ℝ) * w^2 * (1 - w)
          + (g.b3 : ℝ) * w^3 := by positivity
      _ = 3 * g.eval w := by
        simp only [b0, b1, b2, b3, eval]
        push_cast
        ring
  linarith only [hscaled]

/-- Gap after multiplying the targeted squared-norm inequality by 144. -/
def gap (x y : Affine) : Cubic :=
  let ⟨x0, x1⟩ := x
  let ⟨y0, y1⟩ := y
  ⟨36 - (3 * x0^2 + y0^2),
    12 - (6 * x0 * x1 - x0^2 + 2 * y0 * y1 + y0^2),
    -8 - (3 * x1^2 - 2 * x0 * x1 + y1^2 + 2 * y0 * y1),
    x1^2 - y1^2⟩

theorem gap_eval (x y : Affine) (w : ℝ) :
    (gap x y).eval w =
      4 * (3 - w) * (3 + 2 * w) - ((3 - w) * x.eval w ^ 2 + (1 + w) * y.eval w ^ 2) := by
  cases x
  cases y
  simp only [gap, Affine.eval, Cubic.eval]
  push_cast
  ring

def prefixCheckUsing (tc : Affine × Affine) (order : List Mark) (k : ℕ) : Bool :=
  let f := prefixForceUsing tc order k
  let g := gap f.1 f.2
  decide (0 ≤ g.b0 ∧ 0 ≤ g.b1 ∧ 0 ≤ g.b2 ∧ 0 ≤ g.b3)

def prefixCheck (order : List Mark) (k : ℕ) : Bool :=
  prefixCheckUsing (weights order) order k

def orderCheck (order : List Mark) : Bool :=
  decide (prefixForce order 7 = (zeroAffine, zeroAffine)) &&
    (List.range 6).all (fun i => prefixCheck order (i + 1))

theorem order_checks : orders.all orderCheck = true := by
  decide +kernel

theorem balanced_force {order : List Mark}
    (hp : order.Perm cycle) (ho : allowed order = true) :
    prefixForce order 7 = (zeroAffine, zeroAffine) := by
  have h := List.all_eq_true.mp order_checks order (mem_orders.mpr ⟨hp, ho⟩)
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

/-- The unscaled prefix coordinates in the orthogonal basis (aL, bR). -/
noncomputable def prefixCoordsUsing (tc : Affine × Affine) (order : List Mark)
    (k : ℕ) (z : ℝ) : ℝ × ℝ :=
  let f := prefixForceUsing tc order k
  (f.1.eval (4 * z - 1) / 6, f.2.eval (4 * z - 1) / 6)

noncomputable def prefixCoords (order : List Mark) (k : ℕ) (z : ℝ) : ℝ × ℝ :=
  prefixCoordsUsing (weights order) order k z

theorem prefix_norm_sq_of_check {tc : Affine × Affine} {order : List Mark}
    {k : ℕ} (hcheck : prefixCheckUsing tc order k = true)
    {z : ℝ} (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 1 / 2) :
    let (x, y) := prefixCoordsUsing tc order k z
    (1 - z) * x ^ 2 + z * y ^ 2 ≤ (1 - z) * (1 + 8 * z) / 9 := by
  let x := (prefixForceUsing tc order k).1
  let y := (prefixForceUsing tc order k).2
  have hbernstein : (gap x y).bernsteinNonnegative := by
    unfold Cubic.bernsteinNonnegative
    exact of_decide_eq_true hcheck
  have hw0 : 0 ≤ 4 * z - 1 := by linarith only [hz0]
  have hw1 : 4 * z - 1 ≤ 1 := by linarith only [hz1]
  have h := Cubic.nonnegative_on_unit hbernstein hw0 hw1
  rw [gap_eval] at h
  change
    (1 - z) * (x.eval (4 * z - 1) / 6)^2
      + z * (y.eval (4 * z - 1) / 6)^2 ≤ (1 - z) * (1 + 8 * z) / 9
  nlinarith only [h]

/-- All proper symbolic prefixes satisfy the bound for every real z in the slab. -/
theorem prefix_norm_sq {order : List Mark}
    (hp : order.Perm cycle) (ho : allowed order = true)
    {k : ℕ} (hk0 : 1 ≤ k) (hk1 : k ≤ 6)
    {z : ℝ} (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 1 / 2) :
    let (x, y) := prefixCoords order k z
    (1 - z) * x ^ 2 + z * y ^ 2 ≤ (1 - z) * (1 + 8 * z) / 9 := by
  have hm : order ∈ orders := mem_orders.mpr ⟨hp, ho⟩
  have hchecks := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp order_checks order hm)).2
  have hi : k - 1 ∈ List.range 6 := List.mem_range.mpr (by omega)
  have hcheck := List.all_eq_true.mp hchecks (k - 1) hi
  rw [show k - 1 + 1 = k by omega] at hcheck
  exact prefix_norm_sq_of_check hcheck hz0 hz1

end Bellman.SO2.S29

#print axioms Bellman.SO2.S29.order_count
#print axioms Bellman.SO2.S29.weight_bounds
#print axioms Bellman.SO2.S29.balanced_force
#print axioms Bellman.SO2.S29.prefix_norm_sq
