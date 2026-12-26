import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exact rational enclosure arithmetic for the scalar S28 certificate. -/

namespace Bellman.SO2

structure RationalInterval where
  lo : ℚ
  hi : ℚ
  deriving Repr

namespace RationalInterval

def Contains (I : RationalInterval) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def point (x : ℚ) : RationalInterval := ⟨x,x⟩
def add (I J : RationalInterval) : RationalInterval := ⟨I.lo + J.lo, I.hi + J.hi⟩
def neg (I : RationalInterval) : RationalInterval := ⟨-I.hi,-I.lo⟩
def sub (I J : RationalInterval) : RationalInterval := I.add J.neg
def mul (I J : RationalInterval) : RationalInterval :=
  ⟨min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi)),
   max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))⟩
def inv (I : RationalInterval) : RationalInterval := ⟨I.hi⁻¹,I.lo⁻¹⟩
def div (I J : RationalInterval) : RationalInterval := I.mul J.inv

theorem point_contains (x : ℚ) : (point x).Contains (x : ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_contains {I J : RationalInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.add J).Contains (x+y) := by
  exact ⟨by exact_mod_cast add_le_add hx.1 hy.1, by exact_mod_cast add_le_add hx.2 hy.2⟩

theorem neg_contains {I : RationalInterval} {x : ℝ}
    (hx : I.Contains x) : I.neg.Contains (-x) := by
  exact ⟨by exact_mod_cast neg_le_neg hx.2, by exact_mod_cast neg_le_neg hx.1⟩

theorem sub_contains {I J : RationalInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.sub J).Contains (x-y) := by
  simpa only [sub_eq_add_neg] using add_contains hx (neg_contains hy)

private theorem mul_lower {a b x y : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    min (a*y) (b*y) ≤ x*y := by
  rcases le_total 0 y with hy | hy
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha hy)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb hy)

private theorem mul_upper {a b x y : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    x*y ≤ max (a*y) (b*y) := by
  rcases le_total 0 y with hy | hy
  · exact (mul_le_mul_of_nonneg_right hb hy).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right ha hy).trans (le_max_left _ _)

theorem mul_contains {I J : RationalInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.mul J).Contains (x*y) := by
  unfold Contains mul
  push_cast
  constructor
  · apply le_trans _ (mul_lower hx.1 hx.2)
    apply le_min
    · exact (min_le_left _ _).trans (by simpa only [mul_comm] using mul_lower hy.1 hy.2 (y := (I.lo : ℝ)))
    · exact (min_le_right _ _).trans (by simpa only [mul_comm] using mul_lower hy.1 hy.2 (y := (I.hi : ℝ)))
  · apply le_trans (mul_upper hx.1 hx.2)
    apply max_le
    · exact (by simpa only [mul_comm] using mul_upper hy.1 hy.2 (y := (I.lo : ℝ)) :
        (I.lo : ℝ)*y ≤ max ((I.lo : ℝ)*J.lo) ((I.lo : ℝ)*J.hi)).trans (le_max_left _ _)
    · exact (by simpa only [mul_comm] using mul_upper hy.1 hy.2 (y := (I.hi : ℝ)) :
        (I.hi : ℝ)*y ≤ max ((I.hi : ℝ)*J.lo) ((I.hi : ℝ)*J.hi)).trans (le_max_right _ _)

theorem div_contains {I J : RationalInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) (hJ : 0 < J.lo) :
    (I.div J).Contains (x/y) := by
  have h₁ : (0 : ℝ) < (J.lo : ℝ) := by exact_mod_cast hJ
  have h₂ := h₁.trans_le hy.1
  have hh : J.inv.Contains y⁻¹ := by
    unfold Contains inv
    push_cast
    exact ⟨(inv_le_inv₀ (h₂.trans_le hy.2) h₂).2 hy.2,
      (inv_le_inv₀ h₂ h₁).2 hy.1⟩
  exact div_eq_mul_inv x y ▸ mul_contains hx hh

-- A bounded, structurally recursive search proposes the integer square root.
-- Its answer is used only after the rational square inequalities are checked.
private def rootNewton (n : ℕ) : ℕ → ℕ
  | 0 => 1000000
  | k+1 =>
    let r := rootNewton n k
    if r = 0 then 0 else min r ((r+n/r)/2)

private def rootIndex (x : ℚ) : ℕ :=
  rootNewton (Int.toNat (Rat.floor (x*1000000^2))) 9

def sqrt (I : RationalInterval) : RationalInterval :=
  ⟨(rootIndex I.lo : ℚ)/1000000, ((rootIndex I.hi : ℚ)+1)/1000000⟩

def sqrtValid (I : RationalInterval) : Prop :=
  0 ≤ I.sqrt.lo ∧ I.sqrt.lo^2 ≤ I.lo ∧ 0 ≤ I.sqrt.hi ∧ I.hi ≤ I.sqrt.hi^2

instance (I : RationalInterval) : Decidable I.sqrtValid := by unfold sqrtValid; infer_instance

theorem sqrt_contains {I : RationalInterval} {x : ℝ} (hx : I.Contains x) (hI : I.sqrtValid) :
    I.sqrt.Contains (Real.sqrt x) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hI
  have hlo : (0 : ℝ) ≤ I.sqrt.lo := by exact_mod_cast h₁
  have hhi : (0 : ℝ) ≤ I.sqrt.hi := by exact_mod_cast h₃
  have hsqlo : (I.sqrt.lo : ℝ)^2 ≤ (I.lo : ℝ) := by exact_mod_cast h₂
  have hsqhi : (I.hi : ℝ) ≤ (I.sqrt.hi : ℝ)^2 := by exact_mod_cast h₄
  have hnon : 0 ≤ x := (sq_nonneg _).trans (hsqlo.trans hx.1)
  constructor
  · apply (sq_le_sq₀ hlo (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hnon]
    exact hsqlo.trans hx.1
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) hhi).mp
    rw [Real.sq_sqrt hnon]
    exact hx.2.trans hsqhi

/-- Expressions with two interval inputs. Evaluation fails if it cannot
certify the sign condition for a square root or a division. -/
inductive Expression where
  | parameter | root
  | const (q : ℚ)
  | add (a b : Expression)
  | sub (a b : Expression)
  | mul (a b : Expression)
  | div (a b : Expression)
  | sqrt (a : Expression)

namespace Expression

noncomputable def value (z s : ℝ) : Expression → ℝ
  | .parameter => z
  | .root => s
  | .const q => q
  | .add a b => a.value z s + b.value z s
  | .sub a b => a.value z s - b.value z s
  | .mul a b => a.value z s * b.value z s
  | .div a b => a.value z s / b.value z s
  | .sqrt a => Real.sqrt (a.value z s)

def bounds (Z S : RationalInterval) : Expression → Option RationalInterval
  | .parameter => some Z
  | .root => some S
  | .const q => some (point q)
  | .add a b => return (← a.bounds Z S).add (← b.bounds Z S)
  | .sub a b => return (← a.bounds Z S).sub (← b.bounds Z S)
  | .mul a b => return (← a.bounds Z S).mul (← b.bounds Z S)
  | .div a b => do
      let A ← a.bounds Z S
      let B ← b.bounds Z S
      if 0 < B.lo then some (A.div B) else none
  | .sqrt a => do
      let A ← a.bounds Z S
      if A.sqrtValid then some A.sqrt else none

theorem sound {Z S I : RationalInterval} {z s : ℝ} (hz : Z.Contains z)
    (hs : S.Contains s) (e : Expression) (h : e.bounds Z S = some I) :
    I.Contains (e.value z s) := by
  induction e generalizing I with
  | parameter => cases h; exact hz
  | root => cases h; exact hs
  | const q => cases h; exact point_contains q
  | add a b ia ib | sub a b ia ib | mul a b ia ib | div a b ia ib =>
    cases ha : a.bounds Z S <;> cases hb : b.bounds Z S <;>
      simp [bounds, ha, hb, bind, Option.bind] at h
    all_goals
      rename_i A B
      have hA := ia ha
      have hB := ib hb
      first
      | rw [← h]; exact add_contains hA hB
      | rw [← h]; exact sub_contains hA hB
      | rw [← h]; exact mul_contains hA hB
      | rw [← h.2]; exact div_contains hA hB h.1
  | sqrt a ia =>
    cases ha : a.bounds Z S <;> simp [bounds, ha, bind, Option.bind] at h
    rw [← h.2]
    exact sqrt_contains (ia ha) h.1

def checkLo (e : Expression) (Z S : RationalInterval) (c : ℚ) : Bool :=
  match e.bounds Z S with
  | some I => decide (c < I.lo)
  | none => false

def checkHi (e : Expression) (Z S : RationalInterval) (c : ℚ) : Bool :=
  match e.bounds Z S with
  | some I => decide (I.hi < c)
  | none => false

theorem lt_of_checkLo {e : Expression} {c : ℚ} {Z S : RationalInterval} {z s : ℝ}
    (hz : Z.Contains z) (hs : S.Contains s) (h : e.checkLo Z S c = true) :
    (c : ℝ) < e.value z s := by
  cases he : e.bounds Z S with
  | none => simp [checkLo, he] at h
  | some I =>
    have hl : c < I.lo := by simpa [checkLo, he] using h
    exact (show (c : ℝ) < I.lo by exact_mod_cast hl).trans_le (sound hz hs e he).1

theorem lt_of_checkHi {e : Expression} {c : ℚ} {Z S : RationalInterval} {z s : ℝ}
    (hz : Z.Contains z) (hs : S.Contains s) (h : e.checkHi Z S c = true) :
    e.value z s < (c : ℝ) := by
  cases he : e.bounds Z S with
  | none => simp [checkHi, he] at h
  | some I =>
    have hl : I.hi < c := by simpa [checkHi, he] using h
    exact (sound hz hs e he).2.trans_lt (show (I.hi : ℝ) < c by exact_mod_cast hl)

end Expression

end RationalInterval
end Bellman.SO2
