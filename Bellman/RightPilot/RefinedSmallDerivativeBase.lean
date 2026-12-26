import Bellman.RightPilot.SmallDerivative
import Bellman.RightPilot.RefinedSmallDerivativeData

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.SO2.RationalInterval
open Bellman.RightPilot.SmallDerivative Bellman.RightPilot.Refined Bellman.RightPilot.RefinedDerivativeData
noncomputable section
namespace Bellman.RightPilot.RefinedSmallDerivativeBase

def AA : RationalInterval := ⟨87177/100000,87293/100000⟩
def BB : RationalInterval := ⟨48785/100000,48990/100000⟩

theorem ab_sound {z : ℝ} (hz : z ∈ Icc (238/1000:ℝ) (6/25)) :
    AA.Contains (legA z) ∧ BB.Contains (legB z) := by
  constructor
  · norm_num [AA, RationalInterval.Contains, legA]
    exact ⟨(Real.le_sqrt (by norm_num) (by linarith only [hz.2])).2 (by nlinarith only [hz.2]),
      Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [hz.1]⟩⟩
  · norm_num [BB, RationalInterval.Contains, legB]
    exact ⟨(Real.le_sqrt (by norm_num) (by linarith only [hz.1])).2 (by nlinarith only [hz.1]),
      Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [hz.2]⟩⟩

def ti (k : Fin 4) : RationalInterval :=
  (![⟨0,1/400⟩, ⟨1/400,2/400⟩, ⟨2/400,3/400⟩, ⟨3/400,4/400⟩] : Fin 4 → RationalInterval) k
def ci (k : Fin 4) : RationalInterval := ⟨1-((ti k).hi)^2/2, 1⟩
def si (k : Fin 4) : RationalInterval := ⟨(ti k).lo-1/4000000, (ti k).hi⟩

theorem trig_box (k : Fin 4) {t : ℝ}
    (ht : (ti k).Contains t) : (ci k).Contains (Real.cos t) ∧ (si k).Contains (Real.sin t) := by
  have hk : (0:ℝ) ≤ (ti k).lo ∧ ((ti k).hi:ℝ) ≤ 1/100 := by
    fin_cases k <;> norm_num [ti]
  have ht0 : 0 ≤ t := hk.1.trans ht.1
  have ht1 : t ≤ 1/100 := ht.2.trans hk.2
  have hc := Real.one_sub_sq_div_two_le_cos (x := t)
  have hc' : t^2 ≤ (((ti k).hi:ℝ))^2 := pow_le_pow_left₀ ht0 ht.2 _
  have hs : t-t^3/4 ≤ Real.sin t := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h]; norm_num
    · exact (Real.sin_gt_sub_cube h (by linarith only [ht1] : t ≤ 1)).le
  have hs' : t^3 ≤ (1/100:ℝ)^3 := pow_le_pow_left₀ ht0 ht1 _
  have hs'' := Real.sin_le ht0
  simp only [ci, si, RationalInterval.Contains, Rat.cast_sub, Rat.cast_one, Rat.cast_pow,
    Rat.cast_div, Rat.cast_ofNat] 
  exact ⟨⟨by linarith only [hc,hc'], Real.cos_le_one _⟩,
    ⟨by linarith only [ht.1,hs,hs'], hs''.trans ht.2⟩⟩

def bb (j : Fin 40) (k : Fin 4) : Fin 5 → RationalInterval :=
  ![Z j, ⟨87177/100000,87293/100000⟩, ⟨48785/100000,48990/100000⟩, ci k, si k]
def dd (j : Fin 40) : Fin 5 → RationalInterval :=
  ![point (11/20), point (29/20), point (-3/2), point (-11/50), (⟨87177/100000,87293/100000⟩ : RationalInterval).mul (point (29/20))]
def ww (j : Fin 40) (k : Fin 4) : Fin 5 → RationalInterval := fun i =>
  ((![CL j,CN j,CN j,CE j,CE j] : Fin 5 → RationalInterval) i).add
    ((ti k).mul (dd j i))

def masks : List ℕ := [31,255,1536,1792]

theorem bb_sound {z t : ℝ} (j : Fin 40) (k : Fin 4)
    (hz : (Z j).Contains z) (ha : AA.Contains (legA z))
    (hb : BB.Contains (legB z)) (ht : (ti k).Contains t) :
    ∀ i, (bb j k i).Contains (Large.vars z t i) := by
  have h := trig_box k ht
  intro i
  fin_cases i
  · exact hz
  · exact ha
  · exact hb
  · exact h.1
  · exact h.2

theorem dd_sound {z : ℝ} (j : Fin 40) (ha : AA.Contains (legA z)) :
    ∀ i, (dd j i).Contains (SmallDerivative.slope z i) := by
  intro i
  fin_cases i
  · simpa [dd, SmallDerivative.slope] using (point_contains (11/20))
  · simpa [dd, SmallDerivative.slope] using (point_contains (29/20))
  · simpa [dd, SmallDerivative.slope] using (point_contains (-3/2))
  · simpa [dd, SmallDerivative.slope] using (point_contains (-11/50))
  · simpa [dd, SmallDerivative.slope] using mul_contains ha (point_contains (29/20))

theorem ww_sound {z t : ℝ} (j : Fin 40) (k : Fin 4)
    (hl : (CL j).Contains (lam1 z (yRoot z)+lam2 z (yRoot z)))
    (hn : (CN j).Contains (nu z (yRoot z))) (he : (CE j).Contains (eta z (yRoot z)))
    (ha : AA.Contains (legA z)) (ht : (ti k).Contains t) :
    ∀ i, (ww j k i).Contains (small z t i) := by
  have h0 := add_contains hl (mul_contains ht (point_contains (11/20)))
  have h1 := add_contains hn (mul_contains ht (point_contains (29/20)))
  have h2 := add_contains hn (mul_contains ht (point_contains (-3/2)))
  have h3 := add_contains he (mul_contains ht (point_contains (-11/50)))
  have h4 := add_contains he (mul_contains ht (mul_contains ha (point_contains (29/20))))
  intro i
  fin_cases i
  · simpa [ww, small, dd, mul_comm, mul_left_comm, mul_assoc] using h0
  · simpa [ww, small, dd, mul_comm, mul_left_comm, mul_assoc] using h1
  · simpa [ww, small, dd, sub_eq_add_neg, neg_div, mul_neg, mul_comm, mul_left_comm, mul_assoc] using h2
  · simpa [ww, small, dd, sub_eq_add_neg, neg_div, mul_neg, mul_comm, mul_left_comm, mul_assoc] using h3
  · simpa [ww, small, dd, mul_comm, mul_left_comm, mul_assoc] using h4

theorem ti_cover {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/100)) :
    ∃ k : Fin 4, (ti k).Contains t := by
  by_cases h0 : t ≤ 1/400
  · refine ⟨0, ?_⟩
    norm_num [ti, RationalInterval.Contains]
    exact ⟨ht.1,h0⟩
  by_cases h1 : t ≤ 2/400
  · refine ⟨1, ?_⟩
    norm_num [ti, RationalInterval.Contains]
    constructor <;> linarith
  by_cases h2 : t ≤ 3/400
  · refine ⟨2, ?_⟩
    simp [ti, RationalInterval.Contains]
    norm_num
    constructor <;> linarith
  refine ⟨3, ?_⟩
  simp [ti, RationalInterval.Contains]
  norm_num
  constructor <;> linarith [ht.2]


end Bellman.RightPilot.RefinedSmallDerivativeBase



