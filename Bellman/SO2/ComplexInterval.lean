import Bellman.SO2.CisInterval
import Bellman.SO2.Zonotope

/-! Rectangular enclosures for complex forces. The integer centres and
error radii are computed from the enclosing coordinate intervals. -/
namespace Bellman.SO2

namespace GridInterval

theorem contains_iff {X : GridInterval} {x : ℝ} :
    X.Contains x ↔ (X.lo : ℝ)/scale ≤ x ∧ x ≤ (X.hi : ℝ)/scale := by
  simp only [Contains,rational,RationalInterval.Contains,Rat.cast_div,Rat.cast_intCast]

theorem grid_positive : (0 : ℝ) < scale := by exact_mod_cast (show 0 < scale by decide)

def neg (I : GridInterval) : GridInterval := ⟨-I.hi,-I.lo⟩

theorem neg_sound {I : GridInterval} {x : ℝ} (h : I.Contains x) : I.neg.Contains (-x) := by
  rw [contains_iff] at h ⊢
  simpa only [neg,Int.cast_neg,neg_div] using And.intro (neg_le_neg h.2) (neg_le_neg h.1)

def point (x : ℚ) : GridInterval := round (RationalInterval.point x)

theorem point_sound (x : ℚ) : (point x).Contains (x : ℝ) :=
  round_sound (RationalInterval.point_contains x)

def center (X : GridInterval) : ℤ := (X.lo+X.hi)/2

def error (X : GridInterval) : ℤ := max (X.center-X.lo) (X.hi-X.center)

theorem center_error {X : GridInterval} {x : ℝ} (h : X.Contains x) :
    |x - (X.center : ℝ)/scale| ≤ (X.error : ℝ)/scale := by
  rw [contains_iff] at h
  unfold error
  rw [Int.cast_max,Int.cast_sub,Int.cast_sub,← max_div_div_right grid_positive.le, sub_div,sub_div]
  apply abs_le.mpr
  constructor
  · have hh := le_max_left ((X.center : ℝ)/scale-(X.lo : ℝ)/scale)
      ((X.hi : ℝ)/scale-(X.center : ℝ)/scale)
    linarith only [hh,h.1]
  · have hh := le_max_right ((X.center : ℝ)/scale-(X.lo : ℝ)/scale)
      ((X.hi : ℝ)/scale-(X.center : ℝ)/scale)
    linarith only [hh,h.2]

end GridInterval

structure GridPoint where
  x : ℤ
  y : ℤ
  deriving DecidableEq

namespace GridPoint

open GridInterval (scale grid_positive)

instance : Zero GridPoint := ⟨⟨0,0⟩⟩
instance : Add GridPoint := ⟨fun a b => ⟨a.x+b.x,a.y+b.y⟩⟩
instance : Neg GridPoint := ⟨fun a => ⟨-a.x,-a.y⟩⟩

noncomputable def val (P : GridPoint) : ℂ := ⟨(P.x:ℝ)/scale,(P.y:ℝ)/scale⟩

@[simp] theorem val_zero : val 0 = 0 := by
  apply Complex.ext <;> change (↑(0:ℤ) : ℝ)/scale = 0 <;> simp

@[simp] theorem val_add (a b : GridPoint) : (a+b).val = a.val+b.val := by
  apply Complex.ext
  · change (↑(a.x+b.x) : ℝ)/scale = (a.x : ℝ)/scale+(b.x : ℝ)/scale
    push_cast; rw [add_div]
  · change (↑(a.y+b.y) : ℝ)/scale = (a.y : ℝ)/scale+(b.y : ℝ)/scale
    push_cast; rw [add_div]

@[simp] theorem val_neg (a : GridPoint) : (-a).val = -a.val := by
  apply Complex.ext
  · change (↑(-a.x) : ℝ)/scale = -((a.x : ℝ)/scale)
    push_cast; rw [neg_div]
  · change (↑(-a.y) : ℝ)/scale = -((a.y : ℝ)/scale)
    push_cast; rw [neg_div]

def normSq (a : GridPoint) : ℤ := a.x^2+a.y^2

def cross (a b : GridPoint) : ℤ := a.x*b.y-a.y*b.x

def top (a : GridPoint) : Bool := decide (a.y < 0 ∨ a.y = 0 ∧ a.x < 0)

def turn (a : GridPoint) : GridPoint := if a.top then -a else a

def shift (a : GridPoint) : GridPoint := if a.top then a else 0

@[simp] theorem normSq_val (a : GridPoint) :
    ‖a.val‖^2 = (a.normSq : ℝ)/(scale : ℝ)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  unfold normSq val
  push_cast
  simp only [← sq,div_pow,add_div]

theorem norm_le {a : GridPoint} {r : ℤ} (hr : 0 ≤ r) (h : a.normSq ≤ r^2) :
    ‖a.val‖ ≤ (r : ℝ)/scale := by
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (by exact_mod_cast hr) grid_positive.le)).mp
  rw [normSq_val, div_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)

theorem cross_nonneg {a b : GridPoint} (h : 0 ≤ a.cross b) :
    0 ≤ Bellman.SO2.cross a.val b.val := by
  have h' : (0:ℝ) ≤ (a.cross b : ℝ) := by exact_mod_cast h
  unfold cross at h'
  push_cast at h'
  simpa only [Bellman.SO2.cross,val,div_mul_div_comm,← sub_div] using
    div_nonneg h' (mul_nonneg grid_positive.le grid_positive.le)

theorem turn_upper (a : GridPoint) : UpperGenerator a.turn.val := by
  have Test (p : GridPoint) (hy : 0 ≤ p.y) (hx : p.y = 0 → 0 ≤ p.x) :
      UpperGenerator p.val := by
    refine ⟨div_nonneg (by exact_mod_cast hy) grid_positive.le, ?_⟩
    intro hm
    have h : (p.y : ℝ) = 0 := (div_eq_zero_iff.mp hm).resolve_right grid_positive.ne'
    exact div_nonneg (by exact_mod_cast hx (by exact_mod_cast h)) grid_positive.le
  unfold turn top
  split
  · next h =>
    have ht : a.y < 0 ∨ a.y = 0 ∧ a.x < 0 := of_decide_eq_true h
    apply Test <;> rcases ht with h | ⟨hy,hx⟩
    · change 0 ≤ -a.y; omega
    · change 0 ≤ -a.y; omega
    · change -a.y = 0 → 0 ≤ -a.x; omega
    · change -a.y = 0 → 0 ≤ -a.x; omega
  · next h =>
    have ht : ¬ (a.y < 0 ∨ a.y = 0 ∧ a.x < 0) := by
      intro hh
      exact h (decide_eq_true hh)
    exact Test _ (by omega) (by omega)

end GridPoint

structure ComplexInterval where
  re : GridInterval
  im : GridInterval

namespace ComplexInterval

open GridInterval (scale grid_positive)

def Contains (X : ComplexInterval) (z : ℂ) : Prop := X.re.Contains z.re ∧ X.im.Contains z.im

def add (X Y : ComplexInterval) : ComplexInterval := ⟨X.re.add Y.re,X.im.add Y.im⟩
def sub (X Y : ComplexInterval) : ComplexInterval := ⟨X.re.sub Y.re,X.im.sub Y.im⟩
def neg (X : ComplexInterval) : ComplexInterval := ⟨X.re.neg,X.im.neg⟩
def smul (I : GridInterval) (X : ComplexInterval) : ComplexInterval := ⟨I.mul X.re,I.mul X.im⟩
def mul (X Y : ComplexInterval) : ComplexInterval :=
  ⟨(X.re.mul Y.re).sub (X.im.mul Y.im),(X.re.mul Y.im).add (X.im.mul Y.re)⟩

def ofReal (I : GridInterval) : ComplexInterval := ⟨I, GridInterval.point 0⟩

theorem add_sound {X Y : ComplexInterval} {x y : ℂ} (hx : X.Contains x) (hy : Y.Contains y) :
    (X.add Y).Contains (x+y) :=
  ⟨GridInterval.add_sound hx.1 hy.1,GridInterval.add_sound hx.2 hy.2⟩

theorem sub_sound {X Y : ComplexInterval} {x y : ℂ} (hx : X.Contains x) (hy : Y.Contains y) :
    (X.sub Y).Contains (x-y) :=
  ⟨GridInterval.sub_sound hx.1 hy.1,GridInterval.sub_sound hx.2 hy.2⟩

theorem neg_sound {X : ComplexInterval} {x : ℂ} (hx : X.Contains x) : X.neg.Contains (-x) :=
  ⟨GridInterval.neg_sound hx.1,GridInterval.neg_sound hx.2⟩

theorem smul_sound {I : GridInterval} {X : ComplexInterval} {a : ℝ} {x : ℂ}
    (ha : I.Contains a) (hx : X.Contains x) : (smul I X).Contains (a • x) := by
  constructor
  · simpa only [Complex.smul_re,smul_eq_mul] using GridInterval.mul_sound ha hx.1
  · simpa only [Complex.smul_im,smul_eq_mul] using GridInterval.mul_sound ha hx.2

theorem mul_sound {X Y : ComplexInterval} {x y : ℂ} (hx : X.Contains x) (hy : Y.Contains y) :
    (X.mul Y).Contains (x*y) :=
  ⟨GridInterval.sub_sound (GridInterval.mul_sound hx.1 hy.1) (GridInterval.mul_sound hx.2 hy.2),
    GridInterval.add_sound (GridInterval.mul_sound hx.1 hy.2) (GridInterval.mul_sound hx.2 hy.1)⟩

theorem ofReal_sound {I : GridInterval} {a : ℝ} (ha : I.Contains a) : (ofReal I).Contains a :=
  ⟨ha, by simpa only [Rat.cast_zero] using GridInterval.point_sound 0⟩

def atAngle (t : ℚ) : ComplexInterval := ⟨cosInterval t,sinInterval t⟩

theorem atAngle_sound {t : ℚ} (ht : |t| ≤ 1) : (atAngle t).Contains (cis t) := by
  exact ⟨by simpa only [cis_re] using cosInterval_sound ht,
    by simpa only [cis_im] using sinInterval_sound ht⟩

def center (X : ComplexInterval) : GridPoint := ⟨X.re.center,X.im.center⟩

def radius (X : ComplexInterval) : ℤ :=
  (GridInterval.intRoot (X.re.error^2+X.im.error^2).toNat
    (X.re.error+X.im.error).toNat 8 : ℤ)+1

def radiusValid (X : ComplexInterval) : Bool :=
  decide (X.re.error^2+X.im.error^2 ≤ X.radius^2)

theorem center_radius {X : ComplexInterval} {x : ℂ} (h : X.Contains x)
    (hc : X.radiusValid = true) :
    ‖x-X.center.val‖ ≤ (X.radius : ℝ)/scale := by
  have h1 := GridInterval.center_error h.1
  have h2 := GridInterval.center_error h.2
  have hr : X.re.error^2+X.im.error^2 ≤ X.radius^2 := by
    simpa only [radiusValid,decide_eq_true_eq] using hc
  have hrr : (X.re.error : ℝ)^2+(X.im.error : ℝ)^2 ≤ (X.radius : ℝ)^2 := by exact_mod_cast hr
  have hpos : (0 : ℝ) ≤ X.radius := by
    unfold radius
    push_cast
    positivity
  have hx := (sq_le_sq).2 (h1.trans (le_abs_self _))
  have hy := (sq_le_sq).2 (h2.trans (le_abs_self _))
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg hpos grid_positive.le)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [← sq,Complex.sub_re,Complex.sub_im,center,GridPoint.val]
  apply (add_le_add hx hy).trans
  rw [div_pow,div_pow,div_pow,← add_div]
  exact div_le_div_of_nonneg_right hrr (sq_nonneg _)

end ComplexInterval
end Bellman.SO2
