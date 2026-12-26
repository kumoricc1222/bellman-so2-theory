import Bellman.SO2.S28.ContactOrders
import Bellman.SO2.S29.Lower

/-! The B and C orders use only the two opposite forest placements. -/

namespace Bellman.SO2.S28

open S29 (Mark Contacts firstBasis secondBasis)
open S29.Mark

structure ForestWeights where
  first : ℚ
  second : ℚ
  split : ℚ
  deriving Repr

def ForestWeights.mass (w : ForestWeights) : ℚ := w.first + w.second

def ForestWeights.coeffs (w : ForestWeights) : Mark → ℚ × ℚ
  | F => (-w.split, -w.split)
  | M => (w.second, w.second)
  | T => (w.split-w.first, w.split-w.first)
  | r => (w.first, 0)
  | s => (0, -w.second)
  | p => (-w.second, 0)
  | q => (0, w.first)

def ForestWeights.prefixSq (w : ForestWeights) (z : ℚ) (order : List Mark) (k : ℕ) : ℚ :=
  let xs := order.take k
  (1-z) * (xs.map fun m => (w.coeffs m).1).sum^2 +
      z * (xs.map fun m => (w.coeffs m).2).sum^2

def ForestWeights.check (w : ForestWeights) (lo hi : ℚ) (orders : List (List Mark)) : Bool :=
  decide (0 ≤ w.first ∧ 0 ≤ w.second ∧ 0 ≤ w.split ∧ w.split ≤ w.first) &&
  orders.all fun order => (List.range 7).all fun k =>
    decide (w.prefixSq lo order k ≤ 1 ∧ w.prefixSq hi order k ≤ 1)

private noncomputable def value (z : ℝ) (n : ℂ) (u : ℚ × ℚ) : ℂ :=
  (u.1 : ℝ) • firstBasis z n + (u.2 : ℝ) • secondBasis z n

private theorem sum_value (z : ℝ) (n : ℂ) (w : ForestWeights) (xs : List Mark) :
    (xs.map fun m => value z n (w.coeffs m)).sum =
      value z n ((xs.map fun m => (w.coeffs m).1).sum, (xs.map fun m => (w.coeffs m).2).sum) := by
  induction xs with
  | nil => simp [value]
  | cons m xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, value, Rat.cast_add, add_smul]
    abel

private theorem mark_value (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (n : ℂ) (w : ForestWeights) (m : Mark) :
    value z n (w.coeffs m) = match m with
      | F => (w.split : ℝ) • n
      | M => (w.second : ℝ) • (-n)
      | T => ((w.first : ℝ)-w.split) • n
      | r => (w.first : ℝ) • firstBasis z n
      | s => (w.second : ℝ) • (-secondBasis z n)
      | p => (w.second : ℝ) • (-firstBasis z n)
      | q => (w.first : ℝ) • secondBasis z n := by
  have hb : n = -(firstBasis z n + secondBasis z n) := by
    rw [S29.basis_balance z hz0 hz1, neg_neg]
  cases m <;> rw [value, ForestWeights.coeffs] <;> simp only [Rat.cast_sub, Rat.cast_neg, Rat.cast_zero,
    sub_smul, neg_smul, smul_neg, zero_smul, add_zero, zero_add]
  all_goals first | rfl | (conv_rhs => rw [hb]); simp only [smul_neg, smul_add, neg_smul]; abel

private theorem prefix_bound {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    {n : ℂ} (hn : ‖n‖ = 1) {lo hi : ℚ} (hl : (lo : ℝ) ≤ z) (hh : z ≤ (hi : ℝ))
    {w : ForestWeights} {order : List Mark} {k : ℕ}
    (hlo : w.prefixSq lo order k ≤ 1) (hhi : w.prefixSq hi order k ≤ 1) :
    ‖((order.take k).map fun m => value z n (w.coeffs m)).sum‖ ≤ 1 := by
  rw [sum_value]
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [value, S29.norm_basis_comb_sq hz0 hz1 hn, one_pow]
  let x : ℝ := ((order.take k).map fun m => (w.coeffs m).1).sum
  let y : ℝ := ((order.take k).map fun m => (w.coeffs m).2).sum
  change (1-z)*x^2+z*y^2 ≤ 1
  have aux (wz : ℚ) (h : w.prefixSq wz order k ≤ 1) : (1-(wz : ℝ))*x^2+(wz : ℝ)*y^2 ≤ 1 := by
    unfold ForestWeights.prefixSq at h
    dsimp only [x,y]
    exact_mod_cast h
  rcases le_total (y^2) (x^2) with h | h
  · have hp := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)
    nlinarith only [hp, aux lo hlo]
  · have hp := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h)
    nlinarith only [hp, aux hi hhi]

/-- The seven balanced loads give a lower bound for a chronological
contact chain. Repeated vertices are allowed among its marks. -/
theorem forest_mass_le_chain {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    {n : ℂ} (hn : ‖n‖ = 1) {K : Set ℂ} {pts : Mark → ℂ}
    (hc : Contacts (legA z) (legB z) K n pts)
    {order : List Mark} (hp : order.Perm S29.cycle)
    {orders : List (List Mark)} (ho : order ∈ orders)
    {lo hi : ℚ} (hl : (lo : ℝ) ≤ z) (hh : z ≤ (hi : ℝ))
    {w : ForestWeights} (hw : w.check lo hi orders = true)
    {s₀ : ℝ} (h₁ : s₀ ≤ supportCost (legA z) (legB z) K n)
    (h₂ : s₀ ≤ supportCost (legA z) (legB z) K (-n)) :
    (w.mass : ℝ)*s₀ ≤ chainLength (order.map pts) := by
  have hcheck := Bool.and_eq_true_iff.mp hw
  have hlen : order.length = 7 := hp.length_eq
  let xs := order.map fun m => (pts m, value z n (w.coeffs m))
  have hzero : totalForce xs = 0 := by
    simp only [xs, totalForce, List.map_map, Function.comp_apply]
    change (order.map (fun m => value z n (w.coeffs m))).sum = 0
    rw [(hp.map (fun m => value z n (w.coeffs m))).sum_eq, sum_value]
    simp only [S29.cycle, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ForestWeights.coeffs, value]
    push_cast
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        Complex.zero_re, Complex.zero_im, smul_eq_mul] <;> ring
  have hprefix (k : ℕ) (_ : 1 ≤ k) (hk : k < xs.length) : ‖totalForce (xs.take k)‖ ≤ 1 := by
    have hk' : k ∈ List.range 7 := by simpa [xs, hlen] using hk
    have ho' := List.all_eq_true.mp hcheck.2 order ho
    have h := of_decide_eq_true (List.all_eq_true.mp ho' k hk')
    unfold totalForce xs
    rw [← List.map_take, List.map_map]
    exact prefix_bound hz0 hz1 hn hl hh h.1 h.2
  have hwork : totalWork xs ≤ chainLength (order.map pts) := by
    simpa only [xs, List.map_map, Function.comp_apply, one_mul] using balanced_work_le xs hzero hprefix
  have hd : totalWork xs = (w.first : ℝ)*supportCost (legA z) (legB z) K n +
      (w.second : ℝ)*supportCost (legA z) (legB z) K (-n) := by
    simp only [xs, totalWork, List.map_map, Function.comp_apply]
    change (order.map (fun m => dot (value z n (w.coeffs m)) (pts m))).sum = _
    rw [(hp.map (fun m => dot (value z n (w.coeffs m)) (pts m))).sum_eq]
    simp only [S29.cycle, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    simp only [mark_value z hz0 hz1, smul_dot, firstBasis, secondBasis, ← smul_neg,
      hc.at_F, hc.at_T, hc.at_M, hc.at_p, hc.at_q, hc.at_r, hc.at_s, supportCost, mul_neg]
    ring
  rw [hd] at hwork
  have hwpos : 0 ≤ w.first ∧ 0 ≤ w.second ∧ 0 ≤ w.split ∧ w.split ≤ w.first :=
    of_decide_eq_true hcheck.1
  rw [ForestWeights.mass, Rat.cast_add, add_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by exact_mod_cast hwpos.1))
    (mul_le_mul_of_nonneg_left h₂ (by exact_mod_cast hwpos.2.1))).trans hwork

set_option maxRecDepth 10000 in
private theorem c_check : (ForestWeights.mk 2 0 1).check 0 1 cOrders = true := by decide +kernel

/-- C orders have chain length at least twice the common support lower bound. -/
theorem c_chain_lower {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    {n : ℂ} (hn : ‖n‖ = 1) {K : Set ℂ} {pts : Mark → ℂ}
    (hc : Contacts (legA z) (legB z) K n pts)
    {order : List Mark} (hp : order.Perm S29.cycle) (ho : order ∈ cOrders)
    {s₀ : ℝ} (h₁ : s₀ ≤ supportCost (legA z) (legB z) K n)
    (h₂ : s₀ ≤ supportCost (legA z) (legB z) K (-n)) :
    2*s₀ ≤ chainLength (order.map pts) := by
  have h := forest_mass_le_chain hz0 hz1 hn hc hp ho
    (show (↑(0 : ℚ) : ℝ) ≤ z by simpa using hz0)
    (show z ≤ (↑(1 : ℚ) : ℝ) by simpa using hz1) c_check h₁ h₂
  norm_num [ForestWeights.mass] at h
  exact h

end Bellman.SO2.S28
