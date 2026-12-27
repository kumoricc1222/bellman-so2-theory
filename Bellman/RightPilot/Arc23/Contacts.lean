import Bellman.SO2.Model

open Bellman.SO2
namespace Bellman.RightPilot.Arc23.Contacts
noncomputable section

/-! The three linear contacts of S23 §2. All lengths here are signed.
The determinant hypothesis is needed for uniqueness of the linear system.
Positivity and the geometry of the resulting path are separate obligations. -/

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Vec := Fin 3 → ℝ

def det (A : Mat) : ℝ :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
  A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
  A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

def numerator (A : Mat) (y : Vec) : Vec :=
  ![y 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
      A 0 1 * (y 1 * A 2 2 - A 1 2 * y 2) +
      A 0 2 * (y 1 * A 2 1 - A 1 1 * y 2),
    A 0 0 * (y 1 * A 2 2 - A 1 2 * y 2) -
      y 0 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * y 2 - y 1 * A 2 0),
    A 0 0 * (A 1 1 * y 2 - y 1 * A 2 1) -
      A 0 1 * (A 1 0 * y 2 - y 1 * A 2 0) +
      y 0 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)]

def eval (A : Mat) (x : Vec) : Vec :=
  fun i => A i 0 * x 0 + A i 1 * x 1 + A i 2 * x 2

def solution (A : Mat) (y : Vec) : Vec := fun i => numerator A y i / det A

theorem numerator_eq (A : Mat) (x y : Vec) (h : eval A x = y) (i : Fin 3) :
    det A * x i = numerator A y i := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  unfold eval at h0 h1 h2
  fin_cases i
  · change det A * x 0 = numerator A y 0
    simp [det, numerator]
    linear_combination
      (A 1 1 * A 2 2 - A 1 2 * A 2 1) * h0 +
      (A 0 2 * A 2 1 - A 0 1 * A 2 2) * h1 +
      (A 0 1 * A 1 2 - A 0 2 * A 1 1) * h2
  · change det A * x 1 = numerator A y 1
    simp [det, numerator]
    linear_combination
      (A 1 2 * A 2 0 - A 1 0 * A 2 2) * h0 +
      (A 0 0 * A 2 2 - A 0 2 * A 2 0) * h1 +
      (A 0 2 * A 1 0 - A 0 0 * A 1 2) * h2
  · change det A * x 2 = numerator A y 2
    simp [det, numerator]
    linear_combination
      (A 1 0 * A 2 1 - A 1 1 * A 2 0) * h0 +
      (A 0 1 * A 2 0 - A 0 0 * A 2 1) * h1 +
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) * h2

theorem eval_solution (A : Mat) (y : Vec) (hd : det A ≠ 0) :
    eval A (solution A y) = y := by
  funext i
  fin_cases i <;>
    simp [eval, solution, numerator] <;>
    field_simp [hd] <;>
    unfold det <;> ring

theorem eq_solution (A : Mat) (x y : Vec) (hd : det A ≠ 0)
    (h : eval A x = y) : x = solution A y := by
  funext i
  apply (eq_div_iff hd).2
  simpa only [mul_comm (x i)] using numerator_eq A x y h i

def triple (h l k : ℝ) : Vec := ![h,l,k]

def qPoint (P w : ℂ) (h : ℝ) : ℂ := P + h • w
def jPoint (P w u : ℂ) (h l : ℝ) : ℂ := qPoint P w h + l • u
def bPoint (P w u p : ℂ) (h l k : ℝ) : ℂ := jPoint P w u h l + k • p

def d₁ (a b : ℝ) : ℂ := ⟨-a,-b⟩
def d₂ (a b : ℝ) : ℂ := ⟨-b,-a⟩
def d₃ (a b : ℝ) : ℂ := ⟨-a,b⟩

/-- Contact matrix, in the order h, ℓ₂, k. -/
def matrix (a b : ℝ) (w u p n : ℂ) : Mat :=
  ![![dot (d₁ a b) w, dot (d₁ a b) u, 0],
    ![b * dot (d₂ a b) w + a * dot (d₃ a b) w,
      b * dot (d₂ a b) u, b * dot (d₂ a b) p],
    ![dot n w, dot n u, dot n p]]

def rhs (a b ρ : ℝ) (P C n : ℂ) : Vec :=
  ![1 - dot (d₁ a b) P,
    1 - b * dot (d₂ a b) P - a * dot (d₃ a b) P,
    ρ - dot n (P-C)]

/-- The two atomic contacts and the initial arc tangency. -/
def Contact (a b ρ : ℝ) (P C w u p n : ℂ) (h l k : ℝ) : Prop :=
  dot (d₁ a b) (jPoint P w u h l) = 1 ∧
  b * dot (d₂ a b) (bPoint P w u p h l k) + a * dot (d₃ a b) (qPoint P w h) = 1 ∧
  dot n (bPoint P w u p h l k - C) = ρ

theorem contact_iff (a b ρ : ℝ) (P C w u p n : ℂ) (h l k : ℝ) :
    Contact a b ρ P C w u p n h l k ↔
      eval (matrix a b w u p n) (triple h l k) = rhs a b ρ P C n := by
  simp only [Contact, jPoint, bPoint, qPoint, dot_add, dot_smul, dot_sub]
  constructor
  · rintro ⟨h0,h1,h2⟩
    funext i
    fin_cases i <;> simp [eval, matrix, triple, rhs, dot_sub]
    · linear_combination h0
    · linear_combination h1
    · linear_combination h2
  · intro he
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    have h2 := congrFun he 2
    simp [eval, matrix, triple, rhs, dot_sub] at h0 h1 h2
    constructor
    · linear_combination h0
    constructor
    · linear_combination h1
    · linear_combination h2

def contactSolution (a b ρ : ℝ) (P C w u p n : ℂ) : Vec :=
  solution (matrix a b w u p n) (rhs a b ρ P C n)

theorem contactSolution_spec (a b ρ : ℝ) (P C w u p n : ℂ)
    (hd : det (matrix a b w u p n) ≠ 0) :
    Contact a b ρ P C w u p n
      (contactSolution a b ρ P C w u p n 0)
      (contactSolution a b ρ P C w u p n 1)
      (contactSolution a b ρ P C w u p n 2) := by
  apply (contact_iff ..).2
  have ht (x : Vec) : triple (x 0) (x 1) (x 2) = x := by
    funext i
    fin_cases i <;> rfl
  rw [ht]
  exact eval_solution _ _ hd

theorem contactSolution_unique (a b ρ : ℝ) (P C w u p n : ℂ)
    (hd : det (matrix a b w u p n) ≠ 0) {h l k : ℝ}
    (hc : Contact a b ρ P C w u p n h l k) :
    triple h l k = contactSolution a b ρ P C w u p n :=
  eq_solution _ _ _ hd ((contact_iff ..).1 hc)

theorem existsUnique_contact (a b ρ : ℝ) (P C w u p n : ℂ)
    (hd : det (matrix a b w u p n) ≠ 0) :
    ∃! x : ℝ × ℝ × ℝ, Contact a b ρ P C w u p n x.1 x.2.1 x.2.2 := by
  let v := contactSolution a b ρ P C w u p n
  refine ⟨(v 0,v 1,v 2), contactSolution_spec _ _ _ _ _ _ _ _ _ hd, ?_⟩
  rintro ⟨h,l,k⟩ hc
  have he := contactSolution_unique _ _ _ _ _ _ _ _ _ hd hc
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Reconstructed start of the arc lies on its tangent line. -/
theorem start_tangent {a b ρ h l k : ℝ} {P C w u p n : ℂ}
    (hc : Contact a b ρ P C w u p n h l k) :
    dot n (bPoint P w u p h l k - (C + ρ • n)) = ρ * (1 - dot n n) := by
  have he := hc.2.2
  simp only [dot_sub, dot_add, dot_smul] at *
  linear_combination he

theorem start_tangent_unit {a b ρ h l k : ℝ} {P C w u p n : ℂ}
    (hc : Contact a b ρ P C w u p n h l k) (hn : dot n n = 1) :
    dot n (bPoint P w u p h l k - (C + ρ • n)) = 0 := by
  rw [start_tangent hc, hn, sub_self, mul_zero]

/-- Decomposition in the orthonormal frame of a unit radial vector. -/
theorem radial_decompose (n x : ℂ) (hn : dot n n = 1) :
    x = dot n x • n + dot (Complex.I * n) x • (Complex.I * n) := by
  apply Complex.ext <;>
    simp only [dot, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, smul_eq_mul] at *
  · linear_combination -x.re * hn
  · linear_combination -x.im * hn

/-- The last straight segment before the arc has the prescribed tangent
direction. Its signed length is the negative tangential projection. -/
theorem start_segment {B C n : ℂ} {ρ : ℝ} (hn : dot n n = 1)
    (ht : dot n (B-C) = ρ) :
    C + ρ • n - B = (-dot (Complex.I*n) (B-C)) • (Complex.I*n) := by
  have he := radial_decompose n (B-C) hn
  rw [ht] at he
  calc
    C + ρ • n - B = ρ • n - (B-C) := by abel
    _ = _ := by
      conv_lhs => rw [he]
      rw [neg_smul]
      abel

theorem start_length {B C n : ℂ} {ρ : ℝ} (hn : ‖n‖ = 1)
    (ht : dot n (B-C) = ρ) (hs : dot (Complex.I*n) (B-C) ≤ 0) :
    ‖C + ρ • n - B‖ = -dot (Complex.I*n) (B-C) := by
  have hn' : dot n n = 1 := by rw [dot_self, hn, one_pow]
  rw [start_segment hn' ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg (neg_nonneg.mpr hs),
    norm_mul, Complex.norm_I, hn, mul_one, mul_one]

end
end Bellman.RightPilot.Arc23.Contacts
