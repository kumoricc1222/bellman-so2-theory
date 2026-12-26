import Bellman.SO2.GridInterval
import Bellman.SO2.PathLength

/-! Rational enclosures for sine and cosine at rational angles. -/

namespace Bellman.SO2

def cosPolynomial (x : ℚ) : ℚ :=
  1-x^2/2+x^4/24-x^6/720+x^8/40320-x^10/3628800+x^12/479001600

def sinPolynomial (x : ℚ) : ℚ :=
  x-x^3/6+x^5/120-x^7/5040+x^9/362880-x^11/39916800

def trigError : ℚ := 1/1000000000

def cosInterval (x : ℚ) : GridInterval :=
  GridInterval.round ⟨cosPolynomial x-trigError,cosPolynomial x+trigError⟩

def sinInterval (x : ℚ) : GridInterval :=
  GridInterval.round ⟨sinPolynomial x-trigError,sinPolynomial x+trigError⟩

private theorem truncation_coords (x : ℚ) :
    let v := ∑ m ∈ Finset.range 13, ((x : ℝ) : ℂ)^m * Complex.I^m / m.factorial
    v.re = cosPolynomial x ∧ v.im = sinPolynomial x := by
  dsimp only
  norm_num [Finset.sum_range_succ, Complex.I_pow_eq_pow_mod, Complex.mul_re,Complex.mul_im,
    Complex.div_natCast_re,Complex.div_natCast_im,Complex.add_re,Complex.add_im,
    cosPolynomial,sinPolynomial,Nat.factorial]
  have hI : Complex.I^3 = -Complex.I := by rw [pow_succ,Complex.I_sq,neg_one_mul]
  simp only [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,Complex.I_sq,hI,
    Complex.neg_re,Complex.neg_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]
  have hre (k : ℕ) : (((x : ℝ) : ℂ)^k).re = (x : ℝ)^k := by
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  have him (k : ℕ) : (((x : ℝ) : ℂ)^k).im = 0 := by
    rw [← Complex.ofReal_pow,Complex.ofReal_im]
  have hre' (k : ℕ) : ((x : ℂ)^k).re = (x : ℝ)^k := by
    simpa only [Complex.ofReal_ratCast] using hre k
  have him' (k : ℕ) : ((x : ℂ)^k).im = 0 := by
    simpa only [Complex.ofReal_ratCast] using him k
  simp only [hre,him,hre',him',Nat.cast_id,Complex.I_sq,Complex.neg_re,Complex.neg_im,
    Complex.one_re,Complex.one_im]
  have h2r : ∀ k : ℕ, k = 2 → (Complex.I^k).re = -1 := by
    intro k hk; subst k; simp [Complex.I_sq]
  have h2i : ∀ k : ℕ, k = 2 → (Complex.I^k).im = 0 := by
    intro k hk; subst k; simp [Complex.I_sq]
  constructor <;> push_cast <;> simp (discharger := decide) only [h2r,h2i] <;> ring

private theorem cis_point_error (x : ℚ) (hx : |x| ≤ 1) :
    |Real.cos x - (cosPolynomial x : ℝ)| ≤ trigError ∧
    |Real.sin x - (sinPolynomial x : ℝ)| ≤ trigError := by
  let u : ℂ := ((x : ℝ) : ℂ)*Complex.I
  let v : ℂ := ∑ m ∈ Finset.range 13, u^m / m.factorial
  have hn : ‖u‖ ≤ 1 := by
    rw [show ‖u‖ = |(x : ℝ)| by simp [u, norm_mul, Real.norm_eq_abs]]
    exact_mod_cast hx
  have h := Complex.exp_bound' (x := u) (n := 13) (by
    norm_num
    linarith only [hn])
  have hpow : ‖u‖^13 ≤ 1 := pow_le_one₀ (norm_nonneg _) hn
  have hR : ‖cis x - v‖ ≤ (trigError : ℝ) := by
    change ‖Complex.exp u - v‖ ≤ _
    exact h.trans (by norm_num [trigError,Nat.factorial]; linarith only [hpow])
  have hc : v.re = (cosPolynomial x : ℝ) ∧ v.im = (sinPolynomial x : ℝ) := by
    simpa [v,u,mul_pow] using truncation_coords x
  constructor
  · have hh := (Complex.abs_re_le_norm (cis x-v)).trans hR
    simpa only [Complex.sub_re,cis_re,hc.1] using hh
  · have hh := (Complex.abs_im_le_norm (cis x-v)).trans hR
    simpa only [Complex.sub_im,cis_im,hc.2] using hh

theorem cosInterval_sound {x : ℚ} (hx : |x| ≤ 1) :
    (cosInterval x).Contains (Real.cos x) := by
  have h := abs_le.mp (cis_point_error x hx).1
  apply GridInterval.round_sound
  simp only [RationalInterval.Contains,Rat.cast_sub,Rat.cast_add]
  constructor <;> linarith only [h.1,h.2]

theorem sinInterval_sound {x : ℚ} (hx : |x| ≤ 1) :
    (sinInterval x).Contains (Real.sin x) := by
  have h := abs_le.mp (cis_point_error x hx).2
  apply GridInterval.round_sound
  simp only [RationalInterval.Contains,Rat.cast_sub,Rat.cast_add]
  constructor <;> linarith only [h.1,h.2]

end Bellman.SO2
