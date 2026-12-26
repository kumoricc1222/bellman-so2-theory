import Bellman.SO2.Approximation
import Bellman.SO2.S29.AnchorCertificate
import Bellman.SO2.S29.Parameters

/-!
# The S29 lower estimate for a supported symbolic traversal

The input is an ordered list of the seven contact marks with their geometric
support equalities. This file proves the length estimate for every such list.
The weights may be supplied by the cyclic-order certificate or by the
certificate for every order with F before M before T.
-/

open scoped ComplexConjugate

namespace Bellman.SO2.S29

open Mark

noncomputable def firstBasis (z : ℝ) (n : ℂ) : ℂ :=
  legA z • (secondNormal (legA z) (legB z) * n)

noncomputable def secondBasis (z : ℝ) (n : ℂ) : ℂ :=
  legB z • (firstNormal (legA z) (legB z) * n)

theorem basis_balance (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (n : ℂ) :
    firstBasis z n + secondBasis z n = -n := by
  have h := normals_balance (legA z) (legB z) n
  rw [legs_sq hz0 hz1, sub_self, zero_smul] at h
  apply eq_neg_of_add_eq_zero_left
  simpa only [firstBasis, secondBasis, add_assoc, add_comm, add_left_comm] using h

private theorem norm_firstBasis {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    {n : ℂ} (hn : ‖n‖ = 1) : ‖firstBasis z n‖ = legA z := by
  have hb : ‖secondNormal (legA z) (legB z)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (-legA z) * (-legA z) + (-legB z) * (-legB z) = (1 : ℝ)^2
    nlinarith only [legs_sq hz0 hz1]
  simp only [firstBasis, norm_smul, norm_mul, hb, hn, one_mul, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ legA z from Real.sqrt_nonneg _)]

private theorem norm_secondBasis {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    {n : ℂ} (hn : ‖n‖ = 1) : ‖secondBasis z n‖ = legB z := by
  have hb : ‖firstNormal (legA z) (legB z)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (-legB z) * (-legB z) + legA z * legA z = (1 : ℝ)^2
    nlinarith only [legs_sq hz0 hz1]
  simp only [secondBasis, norm_smul, norm_mul, hb, hn, one_mul, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ legB z from Real.sqrt_nonneg _)]

private theorem dot_comm_mul_unit {n : ℂ} (hn : ‖n‖ = 1) (A B : ℂ) :
    dot (A * n) (B * n) = dot A B := by
  have he : conj n * n = 1 := by rw [mul_comm]; exact unit_mul_conj hn
  rw [mul_comm B n, dot_mul_right, ← mul_left_comm A (conj n) n, he, mul_one]

private theorem basis_orthogonal (z : ℝ) {n : ℂ} (hn : ‖n‖ = 1) :
    dot (firstBasis z n) (secondBasis z n) = 0 := by
  rw [firstBasis, secondBasis, smul_dot, dot_smul, dot_comm_mul_unit hn]
  change legA z * (legB z * ((-legA z) * (-legB z) + (-legB z) * legA z)) = 0
  ring

/-- Squared norm in the two perpendicular forest directions. -/
theorem norm_basis_comb_sq {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    {n : ℂ} (hn : ‖n‖ = 1) (x y : ℝ) :
    ‖x • firstBasis z n + y • secondBasis z n‖ ^ 2 = (1 - z) * x^2 + z * y^2 := by
  rw [← dot_self]
  simp only [dot_add, add_dot, smul_dot, dot_smul, dot_comm (secondBasis z n) (firstBasis z n),
    basis_orthogonal z hn, mul_zero, zero_add, add_zero]
  rw [dot_self, dot_self, norm_firstBasis hz hz' hn, norm_secondBasis hz hz' hn,
    legA_sq hz', legB_sq hz]
  ring

private noncomputable def affineValue (z : ℝ) (f : Affine) : ℝ := f.eval (4 * z - 1) / 6

private theorem affineValue_add (z : ℝ) (x y : Affine) :
    affineValue z (x.add y) = affineValue z x + affineValue z y := by
  simp only [affineValue, Affine.eval, Affine.add, Int.cast_add]
  ring

private theorem affineValue_sub (z : ℝ) (x y : Affine) :
    affineValue z (x.sub y) = affineValue z x - affineValue z y := by
  simp only [affineValue, Affine.eval, Affine.sub, Int.cast_sub]
  ring

@[simp] private theorem affineValue_zero (z : ℝ) : affineValue z zeroAffine = 0 := by
  simp [affineValue, Affine.eval, zeroAffine]

@[simp] private theorem affineValue_six (z : ℝ) : affineValue z six = 1 := by
  norm_num [affineValue, Affine.eval, six]

private noncomputable def vecValue (z : ℝ) (n : ℂ) (f : Affine × Affine) : ℂ :=
  affineValue z f.1 • firstBasis z n + affineValue z f.2 • secondBasis z n

private noncomputable def markLoad (z : ℝ) (n : ℂ) (tc : Affine × Affine) (m : Mark) : ℂ :=
  vecValue z n (force tc.1 tc.2 m)

private theorem affine_fold_value (z : ℝ) (n : ℂ) (tc : Affine × Affine) (xs : List Mark) (start : Affine × Affine) :
    vecValue z n (xs.foldl (fun (x, y) m =>
      let (dx, dy) := force tc.1 tc.2 m
      (x.add dx, y.add dy)) start) =
      vecValue z n start + (xs.map (markLoad z n tc)).sum := by
  induction xs generalizing start with
  | nil => simp
  | cons m xs ih =>
    rcases start with ⟨x, y⟩
    have h := ih ((x.add (force tc.1 tc.2 m).1),
      (y.add (force tc.1 tc.2 m).2))
    change vecValue z n (((m :: xs).foldl _ (x, y))) = _
    rw [List.foldl_cons]
    cases hd : force tc.1 tc.2 m
    simp only [hd] at h ⊢
    rw [h, List.map_cons, List.sum_cons]
    simp only [vecValue, markLoad, hd, affineValue_add, add_smul]
    abel

private theorem prefixLoad_eq (z : ℝ) (n : ℂ) (tc : Affine × Affine) (order : List Mark) (k : ℕ) :
    ((order.take k).map (markLoad z n tc)).sum = vecValue z n (prefixForceUsing tc order k) := by
  simpa [prefixForceUsing, vecValue] using
    (affine_fold_value z n tc (order.take k) (zeroAffine, zeroAffine)).symm

private noncomputable def loads (z : ℝ) (n : ℂ) (tc : Affine × Affine) (order : List Mark) (pts : Mark → ℂ) :
    List (ℂ × ℂ) := order.map fun m => (pts m, markLoad z n tc m)

noncomputable def forceRadius (z : ℝ) : ℝ := legA z * D z / 3

private theorem norm_prefixLoad {z : ℝ} (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 1 / 2)
    {n : ℂ} (hn : ‖n‖ = 1) {order : List Mark}
    {tc : Affine × Affine} (hcheck : checksFor tc order = true)
    (k : ℕ) (hk0 : 1 ≤ k) (hk1 : k ≤ 6) :
    ‖((order.take k).map (markLoad z n tc)).sum‖ ≤ forceRadius z := by
  have hz : 0 ≤ z := by linarith only [hz0]
  have hz' : z ≤ 1 := by linarith only [hz1]
  have hρ : 0 ≤ forceRadius z := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (D_pos hz).le) (by norm_num)
  rw [prefixLoad_eq]
  let x := affineValue z (prefixForceUsing tc order k).1
  let y := affineValue z (prefixForceUsing tc order k).2
  have h := prefix_sq_of_checks hcheck hk0 hk1 hz0 hz1
  change (1 - z) * x^2 + z * y^2 ≤ (1 - z) * Q z / 9 at h
  change ‖x • firstBasis z n + y • secondBasis z n‖ ≤ forceRadius z
  apply (sq_le_sq₀ (norm_nonneg _) hρ).mp
  rw [norm_basis_comb_sq hz hz' hn, forceRadius, div_pow, mul_pow, legA_sq hz', D_sq hz]
  norm_num
  exact h

/-- The seven support equalities of the two opposite forest placements. -/
structure Contacts (a b : ℝ) (K : Set ℂ) (n : ℂ) (pts : Mark → ℂ) : Prop where
  at_F : dot n (pts F) = support K n
  at_T : dot n (pts T) = support K n
  at_M : dot (-n) (pts M) = support K (-n)
  at_p : dot (-(secondNormal a b * n)) (pts p) = support K (-(secondNormal a b * n))
  at_q : dot (firstNormal a b * n) (pts q) = support K (firstNormal a b * n)
  at_r : dot (secondNormal a b * n) (pts r) = support K (secondNormal a b * n)
  at_s : dot (-(firstNormal a b * n)) (pts s) = support K (-(firstNormal a b * n))

private theorem markLoad_eq (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (n : ℂ)
    (tc : Affine × Affine) (m : Mark) :
    let t := (evalWeights tc z).1
    let c := (evalWeights tc z).2
    markLoad z n tc m = match m with
      | T => (t - c) • n
      | p => (1 - t) • (-firstBasis z n)
      | q => t • secondBasis z n
      | M => (1 - t) • (-n)
      | r => t • firstBasis z n
      | s => (1 - t) • (-secondBasis z n)
      | F => c • n := by
  let A := firstBasis z n
  let B := secondBasis z n
  have hb : n = -(A + B) := by rw [basis_balance z hz0 hz1, neg_neg]
  let t := affineValue z tc.1
  let c := affineValue z tc.2
  change markLoad z n tc m = match m with
    | T => (t - c) • n
    | p => (1 - t) • (-A)
    | q => t • B
    | M => (1 - t) • (-n)
    | r => t • A
    | s => (1 - t) • (-B)
    | F => c • n
  cases m <;>
    simp only [markLoad, force, vecValue, affineValue_sub, affineValue_zero,
      affineValue_six, zero_smul, zero_add, add_zero] <;>
    (try rfl) <;> (try conv_rhs => rw [hb]) <;>
    apply Complex.ext <;> simp only [t, c, A, B, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, Complex.neg_re, Complex.neg_im, smul_eq_mul] <;> ring

private theorem totalWork_eq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) {n : ℂ}
    {order : List Mark} (hp : order.Perm cycle) {tc : Affine × Affine} {pts : Mark → ℂ} {K : Set ℂ}
    (hc : Contacts (legA z) (legB z) K n pts) :
    totalWork (loads z n tc order pts) =
      (evalWeights tc z).1 * supportCost (legA z) (legB z) K n +
      (1 - (evalWeights tc z).1) * supportCost (legA z) (legB z) K (-n) := by
  have hperm := (hp.map (fun m => dot (markLoad z n tc m) (pts m))).sum_eq
  change ((order.map _).map (fun x : ℂ × ℂ => dot x.2 x.1)).sum = _
  rw [List.map_map]
  change (order.map (fun m => dot (markLoad z n tc m) (pts m))).sum = _
  rw [hperm]
  simp only [cycle, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [markLoad_eq z hz0 hz1, smul_dot, firstBasis, secondBasis, ← smul_neg,
    hc.at_F, hc.at_T, hc.at_M, hc.at_p, hc.at_q, hc.at_r, hc.at_s, supportCost, mul_neg]
  ring

/-- The exact prefix certificate bounds the weighted support cost of any legal contact order. -/
theorem weighted_support_le_of_checks {z : ℝ} (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 1 / 2)
    {K : Set ℂ} {n : ℂ} (hn : ‖n‖ = 1) {pts : Mark → ℂ}
    (hc : Contacts (legA z) (legB z) K n pts) {order : List Mark}
    (hp : order.Perm cycle) {tc : Affine × Affine} (hcheck : checksFor tc order = true) :
    let t := (evalWeights tc z).1
    t * supportCost (legA z) (legB z) K n + (1 - t) * supportCost (legA z) (legB z) K (-n)
      ≤ forceRadius z * chainLength (order.map pts) := by
  have hz : 0 ≤ z := by linarith only [hz0]
  have hz' : z < 1 := by linarith only [hz1]
  have hlen : order.length = 7 := hp.length_eq
  let xs := loads z n tc order pts
  have hzero : totalForce xs = 0 := by
    unfold xs totalForce loads
    rw [List.map_map]
    change (order.map (markLoad z n tc)).sum = 0
    have hl : order.take 7 = order := List.take_of_length_le hlen.le
    rw [← congrArg (fun l : List Mark => (l.map (markLoad z n tc)).sum) hl,
      prefixLoad_eq, full_force_of_checks hcheck]
    simp [vecValue]
  have hprefix (k : ℕ) (hk0 : 1 ≤ k) (hk1 : k < xs.length) :
      ‖totalForce (xs.take k)‖ ≤ forceRadius z := by
    have hk : k ≤ 6 := by
      simp only [xs, loads, List.length_map, hlen] at hk1
      omega
    unfold xs loads totalForce
    rw [← List.map_take, List.map_map]
    exact norm_prefixLoad hz0 hz1 hn hcheck k hk0 hk
  have hwork := balanced_work_le xs hzero hprefix
  have hdot := totalWork_eq (tc := tc) hz hz'.le hp hc
  change _ + _ ≤ _
  rw [← hdot]
  simpa only [xs, loads, List.map_map, Function.comp_apply] using hwork

private theorem cyclic_has_checks {order : List Mark}
    (hp : order.Perm cycle) (ho : allowed order = true) :
    checksFor (weights order) order = true :=
  List.all_eq_true.mp order_checks order (mem_orders.mpr ⟨hp, ho⟩)

theorem weighted_support_le {z : ℝ} (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 1 / 2)
    {K : Set ℂ} {n : ℂ} (hn : ‖n‖ = 1) {pts : Mark → ℂ}
    (hc : Contacts (legA z) (legB z) K n pts) {order : List Mark}
    (hp : order.Perm cycle) (ho : allowed order = true) :
    let t := (weightsAt order z).1
    t * supportCost (legA z) (legB z) K n + (1 - t) * supportCost (legA z) (legB z) K (-n)
      ≤ forceRadius z * chainLength (order.map pts) :=
  weighted_support_le_of_checks hz0 hz1 hn hc hp (cyclic_has_checks hp ho)

/-- A supported legal order has at least the S29 length. The support threshold
can be imposed on the two opposite normals of the certificate alone. -/
theorem lower_bound_of_contacts {z : ℝ} (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 1 / 2)
    {K : Set ℂ} {n : ℂ} (hn : ‖n‖ = 1) {pts : Mark → ℂ}
    (hc : Contacts (legA z) (legB z) K n pts) {order : List Mark}
    (hp : order.Perm cycle) (ho : allowed order = true)
    (hplus : legA z * legB z ≤ supportCost (legA z) (legB z) K n)
    (hminus : legA z * legB z ≤ supportCost (legA z) (legB z) K (-n)) :
    3 * segmentLength z ≤ chainLength (order.map pts) := by
  have hz : 0 ≤ z := by linarith only [hz0]
  have hz' : z < 1 := by linarith only [hz1]
  have hwork := weighted_support_le hz0 hz1 hn hc hp ho
  have hweights := weight_bounds order hz0 hz1
  change 0 ≤ (weightsAt order z).2 ∧ (weightsAt order z).2 ≤ (weightsAt order z).1 ∧
    (weightsAt order z).1 ≤ 1 at hweights
  obtain ⟨hc0, hct, ht1⟩ := hweights
  have hresult : legA z * legB z ≤ forceRadius z * chainLength (order.map pts) := by
    linarith only [mul_le_mul_of_nonneg_left hplus (hc0.trans hct),
      mul_le_mul_of_nonneg_left hminus (sub_nonneg.mpr ht1), hwork]
  have he : forceRadius z * (3 * segmentLength z) = legA z * legB z := by
    unfold forceRadius segmentLength
    field_simp [(D_pos hz).ne']
    ring
  rw [← he] at hresult
  exact le_of_mul_le_mul_left hresult (div_pos (mul_pos (legA_pos hz') (D_pos hz)) (by norm_num))

theorem exists_small_support_of_checks {z : ℝ} (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 1 / 2)
    {K : Set ℂ} {n : ℂ} (hn : ‖n‖ = 1) {pts : Mark → ℂ}
    (hc : Contacts (legA z) (legB z) K n pts) {order : List Mark}
    (hp : order.Perm cycle) {tc : Affine × Affine} (hcheck : checksFor tc order = true)
    (ht : 0 ≤ (evalWeights tc z).1) (ht1 : (evalWeights tc z).1 ≤ 1) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ supportCost (legA z) (legB z) K v ≤
      forceRadius z * chainLength (order.map pts) := by
  let c := forceRadius z * chainLength (order.map pts)
  let t := (evalWeights tc z).1
  change 0 ≤ t at ht
  have hwork := weighted_support_le_of_checks hz0 hz1 hn hc hp hcheck
  by_cases hPlus : supportCost (legA z) (legB z) K n ≤ c
  · exact ⟨n, hn, hPlus⟩
  by_cases hMinus : supportCost (legA z) (legB z) K (-n) ≤ c
  · exact ⟨-n, by simpa using hn, hMinus⟩
  exfalso
  change t * _ + (1 - t) * _ ≤ c at hwork
  rcases eq_or_lt_of_le ht with hzero | htpos
  · rw [← hzero, zero_mul, sub_zero, one_mul, zero_add] at hwork
    exact hMinus hwork
  · have h₁ := mul_lt_mul_of_pos_left (lt_of_not_ge hPlus) htpos
    have h₂ := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hMinus)) (sub_nonneg.mpr ht1)
    linarith only [h₁, h₂, hwork]

theorem exists_small_support_of_contacts {z : ℝ} (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 1 / 2)
    {K : Set ℂ} {n : ℂ} (hn : ‖n‖ = 1) {pts : Mark → ℂ}
    (hc : Contacts (legA z) (legB z) K n pts) {order : List Mark}
    (hp : order.Perm cycle) (ho : allowed order = true) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ supportCost (legA z) (legB z) K v ≤
      forceRadius z * chainLength (order.map pts) := by
  obtain ⟨hw₀, hw₁, hw₂⟩ := weight_bounds order hz0 hz1
  exact exists_small_support_of_checks hz0 hz1 hn hc hp (cyclic_has_checks hp ho) (hw₀.trans hw₁) hw₂

theorem exists_small_support_of_anchor_order {z : ℝ} (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 1 / 2)
    {K : Set ℂ} {n : ℂ} (hn : ‖n‖ = 1) {pts : Mark → ℂ}
    (hc : Contacts (legA z) (legB z) K n pts) {order : List Mark}
    (hp : order.Perm cycle) (ho : hasAnchorOrder order = true) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ supportCost (legA z) (legB z) K v ≤
      forceRadius z * chainLength (order.map pts) := by
  obtain ⟨tc, htc, hcheck⟩ := exists_checkingWeights hp ho
  obtain ⟨hw₀, hw₁, hw₂⟩ := anchorWeights_bounds htc hz0 hz1
  exact exists_small_support_of_checks hz0 hz1 hn hc hp hcheck (hw₀.trans hw₁) hw₂

/-- The cyclic contact premise of the original lower-bound proof. -/
def HasPolygonContacts (z : ℝ) : Prop :=
  ∀ xs : List ℂ, xs ≠ [] →
    ∃ (n : ℂ) (pts : Mark → ℂ) (order : List Mark),
      ‖n‖ = 1 ∧ Contacts (legA z) (legB z) {p | p ∈ xs} n pts ∧
      order.Perm cycle ∧ allowed order = true ∧ chainLength (order.map pts) ≤ chainLength xs

theorem curve_lower_of_polygon_contacts {z : ℝ} (hz0 : 1 / 4 ≤ z) (hz1 : z ≤ 1 / 2)
    (hgeom : HasPolygonContacts z) (γ : Curve) (hγ : Rectifiable γ) (he : EscapesAt z γ) :
    ENNReal.ofReal (3 * segmentLength z) ≤ length γ := by
  have hz : 0 < z := by linarith only [hz0]
  have hz' : z < 1 := by linarith only [hz1]
  have hρ : 0 < forceRadius z := div_pos (mul_pos (legA_pos hz') (D_pos hz.le)) (by norm_num)
  have hfin (xs : List ℂ) (hne : xs ≠ []) : ∃ n : ℂ, ‖n‖ = 1 ∧
      supportCost (legA z) (legB z) {p | p ∈ xs} n ≤ forceRadius z * chainLength xs := by
    obtain ⟨n, pts, order, hn, hc, hp, ho, hl⟩ := hgeom xs hne
    obtain ⟨v, hv, hs⟩ := exists_small_support_of_contacts hz0 hz1 hn hc hp ho
    exact ⟨v, hv, hs.trans (mul_le_mul_of_nonneg_left hl hρ.le)⟩
  have h := length_lower_of_finite_support_bound (legA_pos hz') (legB_pos hz)
    (legs_sq hz.le hz'.le) hρ hfin γ hγ he
  have heq : legA z * legB z / forceRadius z = 3 * segmentLength z := by
    unfold forceRadius segmentLength
    field_simp [(legA_pos hz').ne', (D_pos hz.le).ne']
    ring
  rwa [heq] at h

end Bellman.SO2.S29
