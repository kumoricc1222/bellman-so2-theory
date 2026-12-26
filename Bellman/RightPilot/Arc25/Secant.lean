import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

open Set
namespace Bellman.RightPilot.Arc25

def Secant {ι : Type} [Fintype ι] (x y d : ι → ℝ) (u v : ℝ) : Prop :=
  u - v = ∑ i, d i * (x i - y i)

variable {ι : Type} [Fintype ι] {x y d e : ι → ℝ} {u v a b : ℝ}

theorem secant_var [DecidableEq ι] (j : ι) :
    Secant x y (fun i => if i = j then 1 else 0) (x j) (y j) := by
  classical
  simp [Secant, ite_mul, Finset.sum_ite_eq']

theorem secant_const (c : ℝ) : Secant x y (fun _ => 0) c c := by
  simp [Secant]

theorem Secant.add (h : Secant x y d u v) (g : Secant x y e a b) :
    Secant x y (fun i => d i + e i) (u+a) (v+b) := by
  unfold Secant at *
  simp_rw [add_mul, Finset.sum_add_distrib]
  linarith

theorem Secant.neg (h : Secant x y d u v) :
    Secant x y (fun i => -d i) (-u) (-v) := by
  unfold Secant at *
  simp_rw [neg_mul, Finset.sum_neg_distrib]
  linarith

theorem Secant.sub (h : Secant x y d u v) (g : Secant x y e a b) :
    Secant x y (fun i => d i - e i) (u-a) (v-b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem Secant.mul (h : Secant x y d u v) (g : Secant x y e a b) :
    Secant x y (fun i => d i * a + v * e i) (u*a) (v*b) := by
  unfold Secant at *
  have hs : (∑ i, (d i * a + v * e i) * (x i-y i)) =
      (∑ i, d i * (x i-y i))*a + v*(∑ i, e i * (x i-y i)) := by
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hs, ← h, ← g]
  ring

theorem Secant.inv (h : Secant x y d u v) (hu : 0 < u) (hv : 0 < v) :
    Secant x y (fun i => -d i / (u*v)) u⁻¹ v⁻¹ := by
  unfold Secant at *
  have hs : (∑ i, -d i / (u*v) * (x i-y i)) =
      -(∑ i, d i * (x i-y i)) / (u*v) := by
    simp only [div_eq_mul_inv, ← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hs, ← h]
  field_simp

theorem Secant.sqrt (h : Secant x y d u v) (hu : 0 < u) (hv : 0 < v) :
    Secant x y (fun i => d i / (Real.sqrt u + Real.sqrt v))
      (Real.sqrt u) (Real.sqrt v) := by
  unfold Secant at *
  have hp : 0 < Real.sqrt u + Real.sqrt v :=
    add_pos (Real.sqrt_pos.2 hu) (Real.sqrt_pos.2 hv)
  have hs : (∑ i, d i / (Real.sqrt u + Real.sqrt v) * (x i-y i)) =
      (∑ i, d i * (x i-y i)) / (Real.sqrt u + Real.sqrt v) := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hs, ← h, eq_div_iff hp.ne']
  nlinarith [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]

theorem sin_secant (u v : ℝ) :
    ∃ t ∈ uIcc u v, Real.sin u - Real.sin v = Real.cos t * (u-v) := by
  rcases lt_trichotomy v u with h | h | h
  · obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope Real.sin h
      Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
    refine ⟨t, ?_, ?_⟩
    · rw [uIcc_of_ge h.le]
      exact ⟨ht.1.le, ht.2.le⟩
    · rw [Real.deriv_sin] at he
      exact (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he |>.symm
  · subst v
    exact ⟨u, left_mem_uIcc, by simp⟩
  · obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope Real.sin h
      Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
    refine ⟨t, ?_, ?_⟩
    · rw [uIcc_of_le h.le]
      exact ⟨ht.1.le, ht.2.le⟩
    · rw [Real.deriv_sin] at he
      have := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
      linarith

theorem cos_secant (u v : ℝ) :
    ∃ t ∈ uIcc u v, Real.cos u - Real.cos v = -Real.sin t * (u-v) := by
  rcases lt_trichotomy v u with h | h | h
  · obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope Real.cos h
      Real.continuous_cos.continuousOn Real.differentiable_cos.differentiableOn
    refine ⟨t, ?_, ?_⟩
    · rw [uIcc_of_ge h.le]
      exact ⟨ht.1.le, ht.2.le⟩
    · rw [Real.deriv_cos] at he
      exact (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he |>.symm
  · subst v
    exact ⟨u, left_mem_uIcc, by simp⟩
  · obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope Real.cos h
      Real.continuous_cos.continuousOn Real.differentiable_cos.differentiableOn
    refine ⟨t, ?_, ?_⟩
    · rw [uIcc_of_le h.le]
      exact ⟨ht.1.le, ht.2.le⟩
    · rw [Real.deriv_cos] at he
      have := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
      linarith

end Bellman.RightPilot.Arc25
