import Bellman.RightPilot.LargeInterval
import Bellman.RightPilot.ColumnIdentity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot.RefinedLoose
open Bellman.RightPilot.Large

def masks : List ℕ :=
  [1,2,3,4,6,7,8,12,14,16,24,28,30,256,512,768,1024,2048,3072,4096,6144,7168,8192,12288,14336,15360]

noncomputable def weights (z σ L N E : ℝ) : Fin 5 → ℝ :=
  ![L + 11/20*σ, N + 29/20*σ, N - 3/2*σ, E - 11/50*σ,
    E + legA z*(29/20)*σ]

def boxes : Fin 5 → RationalInterval :=
  ![⟨238/1000,24/100⟩,⟨87177/100000,87293/100000⟩,
    ⟨48785/100000,48990/100000⟩,⟨9999/10000,1⟩,⟨0,1/100⟩]

def weightBoxes : Fin 5 → RationalInterval :=
  ![⟨9301/10000,9613/10000⟩,⟨5682/10000,5976/10000⟩,⟨5532/10000,5831/10000⟩,
    ⟨4842/10000,4935/10000⟩,⟨4864/10000,5062/10000⟩]

private def weighted (m : ℕ) (im : Bool) : RationalInterval :=
  let term (i : Fin 5) := (weightBoxes i).mul
    ((if im then (exprs m i).2 else (exprs m i).1).bound boxes)
  (term 0).add ((term 1).add ((term 2).add ((term 3).add ((term 4).add (RationalInterval.point 0)))))

private def square (m : ℕ) : ℚ :=
  (((weighted m false).mul (weighted m false)).add
    ((weighted m true).mul (weighted m true))).hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem squares_checked : ∀ m ∈ masks, square m ≤ 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem vars_bound {z σ : ℝ} (hz : z ∈ Icc (238/1000 : ℝ) (24/100))
    (hs : σ ∈ Icc (0 : ℝ) (1/100)) : ∀ i, (boxes i).Contains (vars z σ i) := by
  have ha : (87177/100000 : ℝ) ≤ legA z ∧ legA z ≤ 87293/100000 := by
    unfold legA
    constructor
    · apply (Real.le_sqrt (by norm_num) (by linarith [hz.2])).2
      nlinarith only [hz.2]
    · apply (Real.sqrt_le_iff).2
      constructor
      · norm_num
      · nlinarith only [hz.1]
  have hb : (48785/100000 : ℝ) ≤ legB z ∧ legB z ≤ 48990/100000 := by
    unfold legB
    constructor
    · apply (Real.le_sqrt (by norm_num) (by linarith [hz.1])).2
      nlinarith only [hz.1]
    · apply (Real.sqrt_le_iff).2
      constructor
      · norm_num
      · nlinarith only [hz.2]
  have hc : (9999/10000 : ℝ) ≤ Real.cos σ :=
    le_trans (by nlinarith only [hs.1, hs.2, mul_nonneg hs.1 (sub_nonneg.mpr hs.2)] :
      (9999/10000 : ℝ) ≤ 1 - σ^2/2) Real.one_sub_sq_div_two_le_cos
  have hs' : 0 ≤ Real.sin σ ∧ Real.sin σ ≤ 1/100 := by
    refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_gt_three]), ?_⟩
    have hh := Real.abs_sin_le_abs (x := σ)
    rw [abs_of_nonneg hs.1] at hh
    exact (le_abs_self _).trans (hh.trans hs.2)
  intro i
  fin_cases i <;> norm_num [boxes, vars, RationalInterval.Contains] <;>
    constructor <;> linarith only [hz.1, hz.2, ha.1, ha.2, hb.1, hb.2, hc, Real.cos_le_one σ, hs'.1, hs'.2]

private theorem weights_bound {z σ L N E : ℝ}
    (hz : z ∈ Icc (238/1000 : ℝ) (24/100))
    (hs : σ ∈ Icc (0 : ℝ) (1/100))
    (hl : L ∈ Icc (9301/10000 : ℝ) (9558/10000))
    (hn : N ∈ Icc (5682/10000 : ℝ) (5831/10000))
    (he : E ∈ Icc (4864/10000 : ℝ) (4935/10000)) :
    ∀ i, (weightBoxes i).Contains (weights z σ L N E i) := by
  have ha0 : 0 ≤ legA z := Real.sqrt_nonneg _
  have ha1 : legA z ≤ 87293/100000 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, by linarith only [hz.1]⟩
  have hmul0 : 0 ≤ legA z * (29/20) * σ := mul_nonneg (by positivity) hs.1
  have hmul1 : legA z * (29/20) * σ ≤ (87293/100000 : ℝ) * (29/20) * (1/100) := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha1 (by norm_num : (0:ℝ) ≤ 29/20)) hs.1).trans
      (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  intro i
  fin_cases i <;> simp [weightBoxes, weights, RationalInterval.Contains] <;>
    norm_num at * <;> constructor <;>
    linarith only [hl.1, hl.2, hn.1, hn.2, he.1, he.2, hs.1, hs.2, hmul0, hmul1]

private theorem weighted_bound {z σ : ℝ} (w : Fin 5 → ℝ) (m : ℕ) (im : Bool)
    (hb : ∀ i, (boxes i).Contains (vars z σ i))
    (hw : ∀ i, (weightBoxes i).Contains (w i)) :
    (weighted m im).Contains
      (∑ i, w i * (if im then (exprs m i).2 else (exprs m i).1).eval (vars z σ)) := by
  have h (i : Fin 5) := RationalInterval.mul_contains (hw i)
    (Expr.sound boxes (vars z σ) hb (if im then (exprs m i).2 else (exprs m i).1))
  have hh := RationalInterval.add_contains (h 0) (RationalInterval.add_contains (h 1)
    (RationalInterval.add_contains (h 2) (RationalInterval.add_contains (h 3)
      (RationalInterval.add_contains (h 4) (RationalInterval.point_contains 0)))))
  simpa [weighted, Fin.sum_univ_succ] using hh

private theorem norm_checked {z σ : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (w : Fin 5 → ℝ)
    (hb : ∀ i, (boxes i).Contains (vars z σ i))
    (hw : ∀ i, (weightBoxes i).Contains (w i)) (m : ℕ) (hm : m ∈ masks) :
    ‖aePrefixForce z σ 1 w m‖ ≤ 1 := by
  have h (i : Fin 5) := exprs_correct z σ m i
  have hr (i : Fin 5) := congrArg Complex.re (h i)
  have hi (i : Fin 5) := congrArg Complex.im (h i)
  simp only [pointVal] at hr hi
  have hx := weighted_bound w m false hb hw
  have hy := weighted_bound w m true hb hw
  have hx' : (weighted m false).Contains (∑ i, w i • columns z σ m i).re := by
    simpa only [Bool.false_eq_true, ↓reduceIte, hr, Complex.re_sum, Complex.smul_re,
      smul_eq_mul] using hx
  have hy' : (weighted m true).Contains (∑ i, w i • columns z σ m i).im := by
    simpa only [↓reduceIte, hi, Complex.im_sum, Complex.smul_im, smul_eq_mul] using hy
  have hh := RationalInterval.add_contains (RationalInterval.mul_contains hx' hx')
    (RationalInterval.mul_contains hy' hy')
  have hq : (square m : ℝ) ≤ 1 := by exact_mod_cast squares_checked m hm
  have hh' : (∑ i, w i • columns z σ m i).re ^ 2 +
      (∑ i, w i • columns z σ m i).im ^ 2 ≤ 1 := by
    have hh'' := hh.2
    change _ ≤ (square m : ℝ) at hh''
    nlinarith only [hh'', hq]
  rw [prefix_columns hz]
  have hn : ‖∑ i, w i • columns z σ m i‖ ^ 2 =
      (∑ i, w i • columns z σ m i).re ^ 2 +
      (∑ i, w i • columns z σ m i).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith only [hh', hn, norm_nonneg (∑ i, w i • columns z σ m i)]

/-- The common rational enclosure for all loose masks. -/
theorem bounds {z σ L N E : ℝ}
    (hz : z ∈ Icc (238/1000 : ℝ) (24/100))
    (hs : σ ∈ Icc (0 : ℝ) (1/100))
    (hl : L ∈ Icc (9301/10000 : ℝ) (9558/10000))
    (hn : N ∈ Icc (5682/10000 : ℝ) (5831/10000))
    (he : E ∈ Icc (4864/10000 : ℝ) (4935/10000)) :
    ∀ m ∈ masks, ‖aePrefixForce z σ 1 (weights z σ L N E) m‖ ≤ 1 := by
  exact fun m hm => norm_checked ⟨by linarith only [hz.1], by linarith only [hz.2]⟩ _
    (vars_bound hz hs) (weights_bound hz hs hl hn he) m hm

end Bellman.RightPilot.RefinedLoose

