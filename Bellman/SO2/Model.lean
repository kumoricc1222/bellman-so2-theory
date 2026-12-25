import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fixed-chirality Bellman problem

The plane is represented by the complex numbers with their Euclidean metric.
A unit complex multiplier acts by an orientation-preserving rigid rotation.
The three inequalities defining the interior are strict, so touching a side
counts as escaping. Length is the supremum of sums along increasing partitions.
-/

open scoped ENNReal ComplexConjugate
open Set

namespace Bellman.SO2

abbrev Curve := C(unitInterval, ℂ)

noncomputable def length (γ : Curve) : ℝ≥0∞ :=
  eVariationOn (γ : unitInterval → ℂ) univ

def Rectifiable (γ : Curve) : Prop := length γ ≠ ∞

noncomputable def legA (z : ℝ) : ℝ := Real.sqrt (1 - z)
noncomputable def legB (z : ℝ) : ℝ := Real.sqrt z

theorem legA_pos {z : ℝ} (hz : z < 1) : 0 < legA z :=
  Real.sqrt_pos.2 (sub_pos.2 hz)

theorem legB_pos {z : ℝ} (hz : 0 < z) : 0 < legB z := Real.sqrt_pos.2 hz

theorem legA_sq {z : ℝ} (hz : z ≤ 1) : legA z ^ 2 = 1 - z :=
  Real.sq_sqrt (sub_nonneg.2 hz)

theorem legB_sq {z : ℝ} (hz : 0 ≤ z) : legB z ^ 2 = z := Real.sq_sqrt hz

theorem legs_sq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    legA z ^ 2 + legB z ^ 2 = 1 := by
  rw [legA_sq hz1, legB_sq hz0]
  ring

def dot (n p : ℂ) : ℝ := n.re * p.re + n.im * p.im

theorem dot_comm (n p : ℂ) : dot n p = dot p n := by unfold dot; ring

@[simp] theorem dot_add (n p q : ℂ) : dot n (p + q) = dot n p + dot n q := by
  simp [dot, Complex.add_re, Complex.add_im, mul_add, add_assoc, add_left_comm]

@[simp] theorem add_dot (n m p : ℂ) : dot (n + m) p = dot n p + dot m p := by
  rw [dot_comm, dot_add, dot_comm p n, dot_comm p m]

@[simp] theorem dot_neg (n p : ℂ) : dot n (-p) = -dot n p := by
  simp [dot]
  ring

@[simp] theorem neg_dot (n p : ℂ) : dot (-n) p = -dot n p := by
  rw [dot_comm, dot_neg, dot_comm p n]

@[simp] theorem dot_zero (n : ℂ) : dot n 0 = 0 := by simp [dot]

@[simp] theorem dot_smul (r : ℝ) (n p : ℂ) : dot n (r • p) = r * dot n p := by
  simp [dot, Complex.smul_re, Complex.smul_im]
  ring

@[simp] theorem smul_dot (r : ℝ) (n p : ℂ) : dot (r • n) p = r * dot n p := by
  rw [dot_comm, dot_smul, dot_comm p n]

theorem dot_sub (n p q : ℂ) : dot n (p - q) = dot n p - dot n q := by
  rw [sub_eq_add_neg, dot_add, dot_neg, sub_eq_add_neg]

theorem sub_dot (n m p : ℂ) : dot (n - m) p = dot n p - dot m p := by
  rw [dot_comm, dot_sub, dot_comm p n, dot_comm p m]

theorem dot_self (n : ℂ) : dot n n = ‖n‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, dot]

theorem dot_mul_right (n r p : ℂ) : dot n (r * p) = dot (conj r * n) p := by
  simp only [dot, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem dot_eq_re (n p : ℂ) : dot n p = (conj n * p).re := by
  simp [dot, Complex.mul_re]

@[simp] theorem dot_neg_one (p : ℂ) : dot (-1) p = -p.re := by
  rw [neg_dot]
  simp only [dot, Complex.one_re, one_mul, Complex.one_im, zero_mul, add_zero]

@[simp] theorem dot_neg_I (p : ℂ) : dot (-Complex.I) p = -p.im := by
  rw [neg_dot]
  simp only [dot, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]

theorem abs_dot_le (n p : ℂ) : |dot n p| ≤ ‖n‖ * ‖p‖ := by
  rw [dot_eq_re, ← Complex.norm_conj n, ← norm_mul]
  exact Complex.abs_re_le_norm _

theorem dot_le (n p : ℂ) : dot n p ≤ ‖n‖ * ‖p‖ :=
  (le_abs_self _).trans (abs_dot_le n p)

theorem continuous_dot (n : ℂ) : Continuous (dot n) := by
  unfold dot
  fun_prop

def normal (a b : ℝ) : ℂ := ⟨b, a⟩
def firstNormal (a b : ℝ) : ℂ := ⟨-b, a⟩
def secondNormal (a b : ℝ) : ℂ := ⟨-a, -b⟩

theorem normal_norm {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ‖normal a b‖ = 1 := by
  have hs : ‖normal a b‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change b * b + a * a = 1
    nlinarith only [h]
  nlinarith [norm_nonneg (normal a b)]

theorem firstNormal_mul_normal {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    firstNormal a b * normal a b = -1 := by
  apply Complex.ext <;> simp [normal, firstNormal, Complex.mul_re, Complex.mul_im] <;>
    nlinarith only [h]

theorem secondNormal_mul_normal {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    secondNormal a b * normal a b = -Complex.I := by
  apply Complex.ext <;> simp [normal, secondNormal, Complex.mul_re, Complex.mul_im] <;>
    nlinarith only [h]

theorem normals_balance (a b : ℝ) (n : ℂ) :
    b • (firstNormal a b * n) + a • (secondNormal a b * n) + n
      = (1 - (a ^ 2 + b ^ 2)) • n := by
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.mul_re, Complex.mul_im, firstNormal, secondNormal, smul_eq_mul] <;> ring

theorem unit_mul_conj {r : ℂ} (hr : ‖r‖ = 1) : r * conj r = 1 := by
  rw [Complex.mul_conj, ← Complex.sq_norm, hr]
  norm_num

def triangleInterior (a b : ℝ) : Set ℂ :=
  {p | 0 < p.re ∧ 0 < p.im ∧ dot (normal a b) p < a * b}

/-- Rotate and translate the forest in the fixed coordinate system. -/
def placedInterior (a b : ℝ) (r t : ℂ) : Set ℂ :=
  (fun p => r * p + t) '' triangleInterior a b

def Escapes (a b : ℝ) (K : Set ℂ) : Prop :=
  ∀ r : ℂ, ‖r‖ = 1 → ∀ t : ℂ, ∃ p ∈ K, p ∉ placedInterior a b r t

def EscapesAt (z : ℝ) (γ : Curve) : Prop :=
  Escapes (legA z) (legB z) (range γ)

/-- The corresponding condition when the points are expressed in forest coordinates. -/
def Fits (a b : ℝ) (K : Set ℂ) (r t : ℂ) : Prop :=
  ∀ p ∈ K, r * p + t ∈ triangleInterior a b

theorem mem_placedInterior {a b : ℝ} {r t p : ℂ} (hr : ‖r‖ = 1) :
    p ∈ placedInterior a b r t ↔ conj r * (p - t) ∈ triangleInterior a b := by
  have h := unit_mul_conj hr
  have h' : conj r * r = 1 := by rwa [mul_comm]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [add_sub_cancel_right, ← mul_assoc, h', one_mul]
    exact hq
  · intro hp
    refine ⟨conj r * (p - t), hp, ?_⟩
    change r * (conj r * (p - t)) + t = p
    rw [← mul_assoc, h, one_mul, sub_add_cancel]

theorem escapes_iff_no_fit (a b : ℝ) (K : Set ℂ) :
    Escapes a b K ↔ ∀ r : ℂ, ‖r‖ = 1 → ∀ t : ℂ, ¬ Fits a b K r t := by
  classical
  constructor
  · intro he r hr t hf
    obtain ⟨p, hp, hnp⟩ := he (conj r) (by simpa [Complex.norm_conj] using hr) (-conj r * t)
    apply hnp
    refine ⟨r * p + t, hf p hp, ?_⟩
    have h : conj r * r = 1 := by rw [mul_comm]; exact unit_mul_conj hr
    change conj r * (r * p + t) + -conj r * t = p
    rw [mul_add, ← mul_assoc, h, one_mul, neg_mul, add_neg_cancel_right]
  · intro hf r hr t
    have hn := hf (conj r) (by simpa [Complex.norm_conj] using hr) (-(conj r * t))
    unfold Fits at hn
    push_neg at hn
    obtain ⟨p, hp, hnot⟩ := hn
    refine ⟨p, hp, ?_⟩
    rw [mem_placedInterior hr, mul_sub, sub_eq_add_neg]
    exact hnot

noncomputable def support (K : Set ℂ) (n : ℂ) : ℝ := sSup (dot n '' K)

theorem support_attained {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℂ) :
    ∃ p ∈ K, dot n p = support K n := by
  have hI := hK.image (continuous_dot n)
  obtain ⟨x, hmax⟩ := hI.exists_isGreatest (hne.image (dot n))
  obtain ⟨p, hp, rfl⟩ := hmax.1
  exact ⟨p, hp, hmax.csSup_eq.symm⟩

theorem dot_le_support {K : Set ℂ} (hK : IsCompact K) {p : ℂ} (hp : p ∈ K) (n : ℂ) :
    dot n p ≤ support K n :=
  le_csSup (hK.image (continuous_dot n)).bddAbove (mem_image_of_mem _ hp)

theorem support_le {K : Set ℂ} (hne : K.Nonempty) {n : ℂ} {f : ℝ}
    (hf : ∀ p ∈ K, dot n p ≤ f) : support K n ≤ f :=
  csSup_le (hne.image (dot n)) (by rintro _ ⟨p, hp, rfl⟩; exact hf p hp)

theorem support_mono {K L : Set ℂ} (hne : K.Nonempty) (hL : IsCompact L) (hkl : K ⊆ L)
    (n : ℂ) : support K n ≤ support L n :=
  support_le hne fun _ hp => dot_le_support hL (hkl hp) _

noncomputable def placementCost (a b : ℝ) (K : Set ℂ) (r : ℂ) : ℝ :=
  b * support K (conj r * (-1)) + a * support K (conj r * (-Complex.I)) +
    support K (conj r * normal a b)

noncomputable def supportCost (a b : ℝ) (K : Set ℂ) (n : ℂ) : ℝ :=
  b * support K (firstNormal a b * n) + a * support K (secondNormal a b * n) + support K n

theorem supportCost_eq_placementCost {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (K : Set ℂ) (r : ℂ) :
    supportCost a b K (conj r * normal a b) = placementCost a b K r := by
  unfold supportCost placementCost
  rw [mul_left_comm (firstNormal a b), firstNormal_mul_normal hab,
    mul_left_comm (secondNormal a b), secondNormal_mul_normal hab]

private theorem fits_less_placementCost {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) {r t : ℂ}
    (hf : Fits a b K r t) : placementCost a b K r < a * b := by
  obtain ⟨p, hp, hx⟩ := support_attained hK hne (conj r * (-1))
  obtain ⟨q, hq, hy⟩ := support_attained hK hne (conj r * (-Complex.I))
  obtain ⟨s, hs, hn⟩ := support_attained hK hne (conj r * normal a b)
  have hpx : support K (conj r * (-1)) < t.re := by
    rw [← hx, ← dot_mul_right]
    have h := (hf p hp).1
    simp only [Complex.add_re] at h
    rw [dot_neg_one]
    linarith only [h]
  have hqy : support K (conj r * (-Complex.I)) < t.im := by
    rw [← hy, ← dot_mul_right]
    have h := (hf q hq).2.1
    simp only [Complex.add_im] at h
    rw [dot_neg_I]
    linarith only [h]
  have hsz : support K (conj r * normal a b) + (b * t.re + a * t.im) < a * b := by
    have h := (hf s hs).2.2
    rw [dot_add, dot_mul_right, hn] at h
    exact h
  unfold placementCost
  linarith only [mul_lt_mul_of_pos_left hpx hb, mul_lt_mul_of_pos_left hqy ha, hsz]

private theorem exists_fit_of_placementCost {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {K : Set ℂ} (hK : IsCompact K) {r : ℂ} (h : placementCost a b K r < a * b) :
    ∃ t, Fits a b K r t := by
  let x := support K (conj r * (-1))
  let y := support K (conj r * (-Complex.I))
  let w := support K (conj r * normal a b)
  let δ := (a * b - placementCost a b K r) / (2 * (a + b))
  have hδ : 0 < δ := div_pos (sub_pos.2 h) (by positivity)
  have hsum : (a + b) * δ = (a * b - placementCost a b K r) / 2 := by
    dsimp [δ]
    field_simp [show a + b ≠ 0 by positivity]
    ring
  refine ⟨⟨x + δ, y + δ⟩, ?_⟩
  intro p hp
  have hx := dot_le_support hK hp (conj r * (-1))
  have hy := dot_le_support hK hp (conj r * (-Complex.I))
  have hw := dot_le_support hK hp (conj r * normal a b)
  rw [← dot_mul_right] at hx hy hw
  change b * x + a * y + w < a * b at h
  change (a + b) * δ = (a * b - (b * x + a * y + w)) / 2 at hsum
  refine ⟨?_, ?_, ?_⟩
  · change 0 < (r * p).re + (x + δ)
    change dot (-1) (r * p) ≤ x at hx
    rw [dot_neg_one] at hx
    linarith only [hx, hδ]
  · change 0 < (r * p).im + (y + δ)
    change dot (-Complex.I) (r * p) ≤ y at hy
    rw [dot_neg_I] at hy
    linarith only [hy, hδ]
  · change dot (normal a b) (r * p + ⟨x + δ, y + δ⟩) < a * b
    rw [dot_add]
    change dot (normal a b) (r * p) + (b * (x + δ) + a * (y + δ)) < a * b
    change dot (normal a b) (r * p) ≤ w at hw
    linarith only [h, hsum, hw]

theorem escapes_iff_placementCost {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    Escapes a b K ↔ ∀ r : ℂ, ‖r‖ = 1 → a * b ≤ placementCost a b K r := by
  rw [escapes_iff_no_fit]
  constructor
  · intro hf r hr
    by_contra! h
    obtain ⟨t, ht⟩ := exists_fit_of_placementCost ha hb hK h
    exact hf r hr t ht
  · intro h r hr t hf
    exact (not_lt_of_ge (h r hr)) (fits_less_placementCost ha hb hK hne hf)

/-- All positively oriented poses reduce to a support inequality over the unit circle. -/
theorem escapes_iff_supportCost {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ^ 2 + b ^ 2 = 1) {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    Escapes a b K ↔ ∀ n : ℂ, ‖n‖ = 1 → a * b ≤ supportCost a b K n := by
  rw [escapes_iff_placementCost ha hb hK hne]
  constructor
  · intro h n hn
    let r := conj n * normal a b
    have hr : ‖r‖ = 1 := by
      simp [r, norm_mul, Complex.norm_conj, hn, normal_norm hab]
    have hv : conj r * normal a b = n := by
      change conj (conj n * normal a b) * normal a b = n
      rw [map_mul]
      change star (star n) * conj (normal a b) * normal a b = n
      rw [star_star, mul_assoc, mul_comm (conj (normal a b)),
        unit_mul_conj (normal_norm hab), mul_one]
    rw [← hv, supportCost_eq_placementCost hab]
    exact h r hr
  · intro h r hr
    have hn : ‖conj r * normal a b‖ = 1 := by
      simp [norm_mul, Complex.norm_conj, hr, normal_norm hab]
    rw [← supportCost_eq_placementCost hab]
    exact h _ hn

theorem escapesAt_iff_supportCost {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (γ : Curve) :
    EscapesAt z γ ↔
      ∀ n : ℂ, ‖n‖ = 1 → legA z * legB z ≤ supportCost (legA z) (legB z) (range γ) n :=
  escapes_iff_supportCost (legA_pos hz1) (legB_pos hz0) (legs_sq hz0.le hz1.le)
    (isCompact_range γ.continuous) (range_nonempty _)

theorem partition_le_length (γ : Curve) (n : ℕ) {t : ℕ → unitInterval} (ht : Monotone t) :
    (∑ i ∈ Finset.range n, edist (γ (t (i + 1))) (γ (t i))) ≤ length γ :=
  eVariationOn.sum_le _ n ht (fun _ => mem_univ _)

end Bellman.SO2
