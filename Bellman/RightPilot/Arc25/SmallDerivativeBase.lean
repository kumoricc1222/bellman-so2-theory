import Bellman.RightPilot.Arc25.SmallDerivativeData
import Bellman.RightPilot.Arc25.SmallCoefficients

open Set Bellman.SO2 Bellman.SO2.S26 Bellman.SO2.RationalInterval
open Bellman.RightPilot.Scalar Bellman.RightPilot.Arc25.SmallCoefficients
open Bellman.RightPilot.SmallDerivative
namespace Bellman.RightPilot.Arc25.SmallCritical

theorem ab_sound {z : ℝ} (hz : z ∈ Icc (237/1000:ℝ) (119/500)) :
    AA.Contains (legA z) ∧ BB.Contains (legB z) := by
  constructor
  · norm_num [AA, RationalInterval.Contains, legA]
    exact ⟨(Real.le_sqrt (by norm_num) (by linarith only [hz.2])).2 (by nlinarith only [hz.2]),
      Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [hz.1]⟩⟩
  · norm_num [BB, RationalInterval.Contains, legB]
    exact ⟨(Real.le_sqrt (by norm_num) (by linarith only [hz.1])).2 (by nlinarith only [hz.1]),
      Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [hz.2]⟩⟩

theorem trig_box (k : Fin 16) {t : ℝ}
    (ht : (ti k).Contains t) : (ci k).Contains (Real.cos t) ∧ (si k).Contains (Real.sin t) := by
  have hk : (0:ℝ) ≤ (ti k).lo ∧ ((ti k).hi:ℝ) ≤ 1/100 := by
    simp only [ti]
    push_cast
    have kl : (0:ℝ) ≤ (k.val:ℝ) := Nat.cast_nonneg _
    have ku : (k.val:ℝ) ≤ 15 := by exact_mod_cast (show k.val ≤ 15 by omega)
    constructor <;> linarith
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

theorem bb_sound {z t : ℝ} (k : Fin 16)
    (hz : ZZ.Contains z) (ha : AA.Contains (legA z))
    (hb : BB.Contains (legB z)) (ht : (ti k).Contains t) :
    ∀ i, (bb k i).Contains (Large.vars z t i) := by
  have h := trig_box k ht
  intro i
  fin_cases i
  · exact hz
  · exact ha
  · exact hb
  · exact h.1
  · exact h.2

theorem dd_sound {z : ℝ} (ha : AA.Contains (legA z)) :
    ∀ i, (dd i).Contains (SmallDerivative.slope z i) := by
  intro i
  fin_cases i
  · simpa [dd, SmallDerivative.slope] using (point_contains (11/20))
  · simpa [dd, SmallDerivative.slope] using (point_contains (29/20))
  · simpa [dd, SmallDerivative.slope] using (point_contains (-3/2))
  · simpa [dd, SmallDerivative.slope] using (point_contains (-11/50))
  · simpa [dd, SmallDerivative.slope] using mul_contains ha (point_contains (29/20))

theorem ww_sound {z t : ℝ} (j : Fin 4) (k : Fin 16)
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

private theorem cover_aux (n : ℕ) (z : ℝ) (hl : (0:ℝ) ≤ 1600*z)
    (hu : 1600*z ≤ 1+n) :
    ∃ j : ℕ, j ≤ n ∧ (0:ℝ)+j ≤ 1600*z ∧ 1600*z ≤ 1+j := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simpa using hl,by simpa using hu⟩
  | succ n ih =>
    by_cases h : 1600*z ≤ 1+(n:ℝ)
    · obtain ⟨j,hj,h1,h2⟩ := ih h
      exact ⟨j,hj.trans (Nat.le_succ _),h1,h2⟩
    · refine ⟨n+1,le_rfl,?_,?_⟩ <;> push_cast at * <;> linarith


theorem ti_cover {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/100)) :
    ∃ k : Fin 16, (ti k).Contains t := by
  obtain ⟨k,hk,hl,hu⟩ := cover_aux 15 t (by linarith only [ht.1])
    (by norm_num; linarith only [ht.2])
  refine ⟨⟨k,by omega⟩,?_⟩
  simp only [ti,RationalInterval.Contains]
  push_cast
  constructor <;> linarith

theorem root_window {z : ℝ} (j : Fin 40) (hz : (Z j).Contains z)
    (hc : check j = true) : (Y j).Contains (yRoot z) := by
  simp only [check,Bool.and_eq_true] at hc
  have hzl : ((Z j).lo : ℝ) ≤ z := hz.1
  have hzu : z ≤ ((Z j).hi : ℝ) := hz.2
  have hlo : (237/1000 : ℝ) ≤ (Z j).lo := by
    simp only [Z]; push_cast
    have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    linarith
  have hhi : ((Z j).hi : ℝ) ≤ 119/500 := by
    simp only [Z]; push_cast
    have : (j.val : ℝ) ≤ 39 := by exact_mod_cast (show j.val ≤ 39 by omega)
    linarith
  have a := yRootBoxCheck_sound (by linarith only [hlo] : (0:ℝ) < (Z j).lo)
    (by linarith only [hzl, hzu, hhi]) (RationalInterval.point_contains (Z j).lo)
    hc.1.1.1.1.1.1.1.1.1
  have b := yRootBoxCheck_sound (by linarith only [hlo, hzl, hzu] : (0:ℝ) < (Z j).hi)
    (by linarith only [hhi]) (RationalInterval.point_contains (Z j).hi)
    hc.1.1.1.1.1.1.1.1.2
  have h := SmallRootMonotone.yRoot_strictAntiOn.antitoneOn
  have hy : (Y j).Contains (yRoot z) :=
    ⟨b.1.trans (h ⟨hlo.trans hzl, by linarith only [hzu, hhi]⟩
      ⟨by linarith only [hlo, hzl, hzu], by linarith only [hhi]⟩ hzu),
      (h ⟨hlo, by linarith only [hzl, hzu, hhi]⟩
      ⟨hlo.trans hzl, by linarith only [hzu, hhi]⟩ hzl).trans a.2⟩

  exact hy

theorem critical_neg_of_checks
    (cr : ∀ j, check j = true) (cc : ∀ q, CoeffOK q) (cd : ∀ q, DerivOK q)
    {z σ : ℝ} (hz : z ∈ Icc (237/1000:ℝ) (119/500))
    (hs : σ ∈ Icc (0:ℝ) (1/100)) : ∀ m ∈ masks,
      ∃ x, HasDerivAt (fun t => ‖aePrefixForce z t 1 (small z t) m‖ ^ 2) x σ ∧ x < 0 := by
  obtain ⟨j,hj⟩ := SmallCoefficients.cover hz
  let q : Fin 4 := ⟨j.val / 10, by omega⟩
  let i : Fin 10 := ⟨j.val % 10, by omega⟩
  have heq : slot q i = j := Fin.ext (by simp only [slot, q, i]; omega)
  have h := cc q i
  dsimp only at h
  rw [heq] at h
  have hy := root_window j hj (cr j)
  have hl := h.1.sound hj hy
  have hn := h.2.1.sound hj hy
  have he := h.2.2.sound hj hy
  rw [Scalar.L_val] at hl
  rw [Scalar.nuExpr_val] at hn
  rw [Scalar.etaExpr_val] at he
  obtain ⟨k,hk⟩ := ti_cover hs
  obtain ⟨ha,hb⟩ := ab_sound hz
  have hz' : ZZ.Contains z := by norm_num [ZZ, RationalInterval.Contains]; exact hz
  intro m hm
  exact negative_of_boxes (show z ∈ Ioo (0:ℝ) 1 by constructor <;> linarith only [hz.1,hz.2])
    (bb k) (ww q k) dd (bb_sound k hz' ha hb hk)
    (ww_sound q k hl hn he ha hk) (dd_sound ha) m (cd q k m hm)

end Bellman.RightPilot.Arc25.SmallCritical
