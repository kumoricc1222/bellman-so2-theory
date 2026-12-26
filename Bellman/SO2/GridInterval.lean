import Bellman.SO2.RationalInterval
import Mathlib.Data.Nat.Sqrt

/-! Outward rounding on a fixed rational grid. The scalar certificate runs
its arithmetic on integer endpoints to control the size of reductions. -/

namespace Bellman.SO2

structure GridInterval where
  lo : ℤ
  hi : ℤ

namespace GridInterval

def scale : ℤ := 100000000000000

private theorem scale_pos : 0 < scale := by decide
private theorem scale_rat_pos : (0 : ℚ) < scale := by exact_mod_cast scale_pos
private theorem scale_real_pos : (0 : ℝ) < scale := by exact_mod_cast scale_pos

def rational (I : GridInterval) : RationalInterval :=
  ⟨(I.lo : ℚ)/scale, (I.hi : ℚ)/scale⟩

def Contains (I : GridInterval) (x : ℝ) : Prop := I.rational.Contains x

def round (I : RationalInterval) : GridInterval :=
  ⟨Rat.floor (I.lo*scale), -Rat.floor (-I.hi*scale)⟩

theorem round_sound {I : RationalInterval} {x : ℝ} (hx : I.Contains x) :
    (round I).Contains x := by
  have hl : ((Rat.floor (I.lo*scale) : ℤ) : ℚ)/scale ≤ I.lo :=
    (div_le_iff₀ scale_rat_pos).2 (Int.floor_le _)
  have hh : I.hi ≤ (-(Rat.floor (-I.hi*scale)) : ℤ)/ (scale : ℚ) := by
    apply (le_div_iff₀ scale_rat_pos).2
    have h : ((Rat.floor (-I.hi*scale) : ℤ) : ℚ) ≤ -I.hi*scale := Int.floor_le _
    push_cast
    simpa only [neg_mul, neg_neg] using neg_le_neg h
  have hl' : (round I).rational.lo ≤ I.lo := hl
  have hh' : I.hi ≤ (round I).rational.hi := hh
  exact ⟨(show ((round I).rational.lo : ℝ) ≤ I.lo by exact_mod_cast hl').trans hx.1,
    hx.2.trans (show (I.hi : ℝ) ≤ (round I).rational.hi by exact_mod_cast hh')⟩

def add (I J : GridInterval) : GridInterval := ⟨I.lo+J.lo, I.hi+J.hi⟩
def sub (I J : GridInterval) : GridInterval := ⟨I.lo-J.hi, I.hi-J.lo⟩

theorem add_sound {I J : GridInterval} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x+y) := by
  have hr : (I.add J).rational = I.rational.add J.rational := by
    simp only [rational, add, RationalInterval.add, Int.cast_add, add_div]
  show (I.add J).rational.Contains (x+y)
  rw [hr]
  exact RationalInterval.add_contains hx hy

theorem sub_sound {I J : GridInterval} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  have hr : (I.sub J).rational = I.rational.sub J.rational := by
    unfold rational sub RationalInterval.sub RationalInterval.add RationalInterval.neg
    push_cast
    simp only [sub_div, sub_eq_add_neg, add_div, neg_div]
  show (I.sub J).rational.Contains (x-y)
  rw [hr]
  exact RationalInterval.sub_contains hx hy

private theorem floor_div_le (a b : ℤ) (hb : 0 < b) : ((a/b : ℤ) : ℝ) ≤ (a : ℝ)/(b : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private theorem le_ceil_div (a b : ℤ) (hb : 0 < b) : (a : ℝ)/(b : ℝ) ≤ ((-((-a)/b) : ℤ) : ℝ) := by
  have h := neg_le_neg (floor_div_le (-a) b hb)
  push_cast at h ⊢
  simpa only [neg_div, neg_neg] using h

private def minProd (I J : GridInterval) : ℤ :=
  min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi))

private def maxProd (I J : GridInterval) : ℤ :=
  max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))

def mul (I J : GridInterval) : GridInterval := ⟨minProd I J / scale, -((-maxProd I J)/scale)⟩

theorem mul_sound {I J : GridInterval} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  let K := I.rational.mul J.rational
  have hK := RationalInterval.mul_contains hx hy
  change K.Contains (x*y) at hK
  have hmin : (K.lo : ℝ) = (minProd I J : ℤ) / (scale : ℝ)^2 := by
    simp only [K, rational, RationalInterval.mul, minProd, Rat.cast_min, Rat.cast_mul,
      Rat.cast_div, Rat.cast_intCast, Int.cast_min, Int.cast_mul, div_mul_div_comm, ← pow_two]
    push_cast
    simp only [min_div_div_right (sq_nonneg (scale : ℝ))]
  have hmax : (K.hi : ℝ) = (maxProd I J : ℤ) / (scale : ℝ)^2 := by
    simp only [K, rational, RationalInterval.mul, maxProd, Rat.cast_max, Rat.cast_mul,
      Rat.cast_div, Rat.cast_intCast, Int.cast_max, Int.cast_mul, div_mul_div_comm, ← pow_two]
    push_cast
    simp only [max_div_div_right (sq_nonneg (scale : ℝ))]
  have hl := div_le_div_of_nonneg_right (floor_div_le (minProd I J) scale scale_pos) scale_real_pos.le
  have hh := div_le_div_of_nonneg_right (le_ceil_div (maxProd I J) scale scale_pos) scale_real_pos.le
  rw [div_div, ← pow_two, ← hmin] at hl
  rw [div_div, ← pow_two, ← hmax] at hh
  show (I.mul J).rational.Contains (x*y)
  unfold RationalInterval.Contains mul rational
  push_cast at hh ⊢
  exact ⟨hl.trans hK.1, hK.2.trans hh⟩

def inv (I : GridInterval) : GridInterval := ⟨scale^2/I.hi, -((-scale^2)/I.lo)⟩

theorem inv_sound {I : GridInterval} {x : ℝ} (hx : I.Contains x) (hI : 0 < I.lo) :
    I.inv.Contains x⁻¹ := by
  have hl : (I.lo : ℝ) / scale ≤ x := by simpa only [rational, Rat.cast_div, Rat.cast_intCast] using hx.1
  have hh : x ≤ (I.hi : ℝ) / scale := by simpa only [rational, Rat.cast_div, Rat.cast_intCast] using hx.2
  have hp : 0 < (I.lo : ℝ) / scale := div_pos (by exact_mod_cast hI) scale_real_pos
  have hxpos := hp.trans_le hl
  have hhpos := hxpos.trans_le hh
  have hhh : (0 : ℝ) < (I.hi : ℝ) := by simpa only [zero_mul] using (lt_div_iff₀ scale_real_pos).mp hhpos
  have hih : 0 < I.hi := by exact_mod_cast hhh
  have hn (b : ℤ) (hb : b ≠ 0) : (((scale^2 : ℤ) : ℝ)/(b : ℝ))/(scale : ℝ) = ((b : ℝ)/scale)⁻¹ := by
    push_cast
    field_simp [scale_real_pos.ne', show (b : ℝ) ≠ 0 by exact_mod_cast hb]
    ring
  have h₁ := div_le_div_of_nonneg_right (floor_div_le (scale^2) I.hi hih) scale_real_pos.le
  have h₂ := div_le_div_of_nonneg_right (le_ceil_div (scale^2) I.lo hI) scale_real_pos.le
  rw [hn I.hi hih.ne'] at h₁
  rw [hn I.lo hI.ne'] at h₂
  show I.inv.rational.Contains x⁻¹
  unfold RationalInterval.Contains inv rational
  push_cast at h₂ ⊢
  exact ⟨h₁.trans ((inv_le_inv₀ hhpos hxpos).2 hh),
    ((inv_le_inv₀ hxpos hp).2 hl).trans h₂⟩

def intRoot (n start : ℕ) : ℕ → ℕ
  | 0 => start
  | k+1 =>
    let r := intRoot n start k
    if r = 0 then 0 else min r ((r+n/r)/2)

def sqrt (I : GridInterval) : GridInterval :=
  ⟨intRoot (I.lo*scale).toNat scale.toNat 25, (intRoot (I.hi*scale).toNat scale.toNat 25 : ℤ)+1⟩

def sqrtCheck (I R : GridInterval) : Bool :=
  decide (0 ≤ R.lo ∧ R.lo^2 ≤ I.lo*scale ∧ 0 ≤ R.hi ∧ I.hi*scale ≤ R.hi^2)

theorem sqrt_sound {I R : GridInterval} {x : ℝ} (hx : I.Contains x) (h : sqrtCheck I R = true) :
    R.Contains (Real.sqrt x) := by
  have hc : 0 ≤ R.lo ∧ R.lo^2 ≤ I.lo*scale ∧ 0 ≤ R.hi ∧ I.hi*scale ≤ R.hi^2 := of_decide_eq_true h
  have hlo : (0 : ℝ) ≤ R.lo := by exact_mod_cast hc.1
  have hhi : (0 : ℝ) ≤ R.hi := by exact_mod_cast hc.2.2.1
  have hsqlo : (R.lo : ℝ)^2 ≤ (I.lo : ℝ)*scale := by exact_mod_cast hc.2.1
  have hsqhi : (I.hi : ℝ)*scale ≤ (R.hi : ℝ)^2 := by exact_mod_cast hc.2.2.2
  have hax : (I.lo : ℝ)/scale ≤ x := by
    simpa only [rational, Rat.cast_div, Rat.cast_intCast] using hx.1
  have hxb : x ≤ (I.hi : ℝ)/scale := by
    simpa only [rational, Rat.cast_div, Rat.cast_intCast] using hx.2
  have hnon : 0 ≤ x := (div_nonneg
    (nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hsqlo) scale_real_pos) scale_real_pos.le).trans hax
  have hl : (R.lo : ℝ)/scale ≤ Real.sqrt x := by
    apply (sq_le_sq₀ (div_nonneg hlo scale_real_pos.le) (Real.sqrt_nonneg _)).mp
    rw [div_pow, Real.sq_sqrt hnon]
    apply (div_le_iff₀ (pow_pos scale_real_pos 2)).2
    have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ scale_real_pos).1 hax) scale_real_pos.le
    nlinarith only [hsqlo,h1]
  have hh : Real.sqrt x ≤ (R.hi : ℝ)/scale := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (div_nonneg hhi scale_real_pos.le)).mp
    rw [div_pow, Real.sq_sqrt hnon]
    apply (le_div_iff₀ (pow_pos scale_real_pos 2)).2
    have h1 := mul_le_mul_of_nonneg_right ((le_div_iff₀ scale_real_pos).1 hxb) scale_real_pos.le
    nlinarith only [hsqhi,h1]
  exact ⟨by simpa only [rational, Rat.cast_div, Rat.cast_intCast] using hl,
    by simpa only [rational, Rat.cast_div, Rat.cast_intCast] using hh⟩

end GridInterval

namespace RationalInterval.Expression

def gridBounds (Z S : GridInterval) : Expression → Option GridInterval
  | .parameter => some Z
  | .root => some S
  | .const q => some (GridInterval.round (point q))
  | .add a b => return (← a.gridBounds Z S).add (← b.gridBounds Z S)
  | .sub a b => return (← a.gridBounds Z S).sub (← b.gridBounds Z S)
  | .mul a b => return (← a.gridBounds Z S).mul (← b.gridBounds Z S)
  | .div a b => do
      let A ← a.gridBounds Z S
      let B ← b.gridBounds Z S
      if 0 < B.lo then some (A.mul B.inv) else none
  | .sqrt a => do
      let A ← a.gridBounds Z S
      if A.sqrtCheck A.sqrt then some A.sqrt else none

set_option maxHeartbeats 2000000 in
theorem grid_sound {Z S I : GridInterval} {z s : ℝ} (hz : Z.Contains z)
    (hs : S.Contains s) (e : Expression) (h : e.gridBounds Z S = some I) :
    I.Contains (e.value z s) := by
  induction e generalizing I with
  | parameter => cases h; exact hz
  | root => cases h; exact hs
  | const q => cases h; exact GridInterval.round_sound (point_contains q)
  | add a b ia ib | sub a b ia ib | mul a b ia ib | div a b ia ib =>
    cases ha : a.gridBounds Z S <;> cases hb : b.gridBounds Z S <;>
      simp [gridBounds, ha, hb, bind, Option.bind] at h
    all_goals
      have hA := ia ha
      have hB := ib hb
      first
      | rw [← h]; exact GridInterval.add_sound hA hB
      | rw [← h]; exact GridInterval.sub_sound hA hB
      | rw [← h]; exact GridInterval.mul_sound hA hB
      | rw [← h.2, value, div_eq_mul_inv]
        exact GridInterval.mul_sound hA (GridInterval.inv_sound hB h.1)
  | sqrt a ia =>
    cases ha : a.gridBounds Z S <;> simp [gridBounds, ha, bind, Option.bind] at h
    rw [← h.2]
    exact GridInterval.sqrt_sound (ia ha) h.1

def gridLo (e : Expression) (Z S : RationalInterval) (c : ℚ) : Bool :=
  match e.gridBounds (GridInterval.round Z) (GridInterval.round S) with
  | some I => decide (c < I.rational.lo)
  | none => false

def gridHi (e : Expression) (Z S : RationalInterval) (c : ℚ) : Bool :=
  match e.gridBounds (GridInterval.round Z) (GridInterval.round S) with
  | some I => decide (I.rational.hi < c)
  | none => false

theorem lt_of_gridLo {e : Expression} {c : ℚ} {Z S : RationalInterval} {z s : ℝ}
    (hz : Z.Contains z) (hs : S.Contains s) (h : e.gridLo Z S c = true) :
    (c : ℝ) < e.value z s := by
  cases he : e.gridBounds (GridInterval.round Z) (GridInterval.round S) with
  | none => simp [gridLo, he] at h
  | some I =>
    have hl : c < I.rational.lo := by simpa [gridLo, he] using h
    exact (show (c : ℝ) < I.rational.lo by exact_mod_cast hl).trans_le
      (grid_sound (GridInterval.round_sound hz) (GridInterval.round_sound hs) e he).1

theorem lt_of_gridHi {e : Expression} {c : ℚ} {Z S : RationalInterval} {z s : ℝ}
    (hz : Z.Contains z) (hs : S.Contains s) (h : e.gridHi Z S c = true) :
    e.value z s < (c : ℝ) := by
  cases he : e.gridBounds (GridInterval.round Z) (GridInterval.round S) with
  | none => simp [gridHi, he] at h
  | some I =>
    have hl : I.rational.hi < c := by simpa [gridHi, he] using h
    exact (grid_sound (GridInterval.round_sound hz) (GridInterval.round_sound hs) e he).2.trans_lt
      (show (I.rational.hi : ℝ) < c by exact_mod_cast hl)

end RationalInterval.Expression

end Bellman.SO2
