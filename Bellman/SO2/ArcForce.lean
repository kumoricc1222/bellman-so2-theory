import Bellman.SO2.PathLength
import Bellman.SO2.Polygonal

/-!
# Arbitrary selections of arc forces remain in a disk

A sequence of points with constant norm has successive increments.
If distinct increments have nonnegative scalar products, replacing each
increment by an arbitrary fraction of it cannot increase the initial
norm. This gives both endpoint estimates for a short circular window,
even when the corresponding support contacts are visited out of angle order.
-/

open Set

namespace Bellman.SO2

theorem norm_add_sq_dot (x y : ℂ) :
    ‖x+y‖^2 = ‖x‖^2 + 2*dot x y + ‖y‖^2 := by
  rw [← dot_self, add_dot, dot_add, dot_add, dot_comm y x, dot_self, dot_self]
  ring

/-- Every fractional subcollection of forward increments stays in the same disk. -/
theorem norm_le_of_fractional_increments (u : ℕ → ℂ) (c : ℕ → ℝ) (n : ℕ) {R : ℝ}
    (hu : ∀ i ≤ n, ‖u i‖ = R)
    (hc : ∀ i < n, c i ∈ Icc 0 1)
    (hdot : ∀ i j, i < j → j < n → 0 ≤ dot (u i.succ-u i) (u j.succ-u j)) :
    ‖u 0 + ∑ i ∈ Finset.range n, c i • (u i.succ-u i)‖ ≤ R := by
  induction n with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using (hu 0 le_rfl).le
  | succ n ih =>
    let d (i : ℕ) := u i.succ-u i
    let v := u 0 + ∑ i ∈ Finset.range n, c i • d i
    have hn : n ≤ n.succ := Nat.le_succ n
    have hv : ‖v‖ ≤ R :=
      ih (fun i hi => hu i (hi.trans hn)) (fun i hi => hc i (hi.trans_le hn))
        (fun i j hij hj => hdot i j hij (hj.trans_le hn))
    have htel : ∑ i ∈ Finset.range n, d i = u n - u 0 := Finset.sum_range_sub u n
    have he : v-u n = ∑ i ∈ Finset.range n, (c i-1) • d i := by
      simp only [v, sub_smul, one_smul, Finset.sum_sub_distrib, htel]
      abel
    have hdot' : dot (v-u n) (d n) ≤ 0 := by
      rw [he, dot_comm, dot_sum_right]
      exact Finset.sum_nonpos fun i hi => by
        have hin := Finset.mem_range.mp hi
        rw [dot_smul, dot_comm (d n)]
        exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 (hc i (hin.trans_le hn)).2) (hdot i n hin (Nat.lt_succ_self n))
    have heq : ‖u n + d n‖ = ‖u n‖ := by
      have he' : u n+d n = u n.succ := by dsimp [d]; abel
      rw [he', hu n.succ le_rfl, hu n hn]
    have heq' : 2*dot (u n) (d n)+‖d n‖^2 = 0 := by
      have hh := congrArg (fun x : ℝ => x^2) heq
      change ‖u n + d n‖^2 = ‖u n‖^2 at hh
      rw [norm_add_sq_dot] at hh
      linarith only [hh]
    have hfull : ‖v+d n‖ ≤ ‖v‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_add_sq_dot]
      rw [sub_dot] at hdot'
      linarith only [heq', hdot']
    have hn' := hc n (Nat.lt_succ_self n)
    have hv' : v+c n • d n = (1-c n) • v + c n • (v+d n) := by
      simp only [sub_smul, one_smul, smul_add]
      abel
    change ‖u 0 + ∑ i ∈ Finset.range n.succ, c i • d i‖ ≤ R
    rw [Finset.sum_range_succ, ← add_assoc]
    change ‖v+c n • d n‖ ≤ R
    rw [hv']
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hn'.2),
      Real.norm_of_nonneg hn'.1]
    calc
      _ ≤ (1-c n)*R+c n*R := add_le_add
        (mul_le_mul_of_nonneg_left hv (sub_nonneg.2 hn'.2))
        (mul_le_mul_of_nonneg_left (hfull.trans hv) hn'.1)
      _ = _ := by ring

theorem tangent_chord (s t : ℝ) :
    tangent t - tangent s = -(2 * Real.sin ((t-s)/2)) • cis ((s+t)/2) := by
  have h₁ : t = (s+t)/2+(t-s)/2 := by ring
  have h₂ : s = (s+t)/2-(t-s)/2 := by ring
  apply Complex.ext
  · simp only [Complex.sub_re, tangent_re, Complex.smul_re, smul_eq_mul, cis_re]
    rw [congrArg Real.sin h₁, congrArg Real.sin h₂, Real.sin_add, Real.sin_sub]
    ring
  · simp only [Complex.sub_im, tangent_im, Complex.smul_im, smul_eq_mul, cis_im]
    rw [congrArg Real.cos h₁, congrArg Real.cos h₂, Real.cos_add, Real.cos_sub]
    ring

theorem tangent_chords_dot_nonneg {s t u v : ℝ}
    (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) (hw : v-s ≤ Real.pi/2) :
    0 ≤ dot (tangent t-tangent s) (tangent v-tangent u) := by
  have hpi := Real.pi_pos
  have h₁ := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ (t-s)/2 by linarith only [hst])
    (show (t-s)/2 ≤ Real.pi by linarith only [hw, htu, huv, hpi])
  have h₂ := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ (v-u)/2 by linarith only [huv])
    (show (v-u)/2 ≤ Real.pi by linarith only [hw, hst, htu, hpi])
  have h₃ : 0 ≤ dot (cis ((s+t)/2)) (cis ((u+v)/2)) := by
    simp only [dot, cis_re, cis_im, ← Real.cos_sub]
    apply Real.cos_nonneg_of_mem_Icc
    exact ⟨by linarith only [hw, hst, huv], by linarith only [hst, htu, huv, hpi]⟩
  rw [tangent_chord s t, tangent_chord u v, smul_dot, dot_smul]
  rw [← mul_assoc, neg_mul_neg]
  positivity

/-- The initial circular tail is in the unit disk for any set of selected subarcs. -/
theorem initial_arc_force_le {t : ℕ → ℝ} {c : ℕ → ℝ} {n : ℕ}
    (ht : MonotoneOn t (Iic n)) (hwidth : t n - t 0 ≤ Real.pi/2)
    (hc : ∀ i < n, c i ∈ Icc 0 1) :
    ‖tangent (t 0) + ∑ i ∈ Finset.range n, c i • (tangent (t i.succ)-tangent (t i))‖ ≤ 1 := by
  apply norm_le_of_fractional_increments (tangent ∘ t) c n (fun _ _ => norm_tangent _) hc
  intro i j hij hj
  have h₁ : i.succ ≤ n := Nat.succ_le_of_lt (hij.trans hj)
  have h₂ : j.succ ≤ n := Nat.succ_le_of_lt hj
  have h₃ : i ≤ n := (Nat.le_succ i).trans h₁
  have h₄ : j ≤ n := (Nat.le_succ j).trans h₂
  exact tangent_chords_dot_nonneg (ht h₃ h₁ (Nat.le_succ i))
    (ht h₁ h₄ (Nat.succ_le_of_lt hij)) (ht h₄ h₂ (Nat.le_succ j))
    (by
      have ha := ht h₂ (show n ∈ Iic n from mem_Iic.mpr le_rfl) h₂
      have hb := ht (show 0 ∈ Iic n from mem_Iic.mpr (Nat.zero_le _)) h₃ (Nat.zero_le _)
      linarith only [hwidth, ha, hb])

/-- The same estimate at the final end of the circular window. -/
theorem terminal_arc_force_le {t : ℕ → ℝ} {c : ℕ → ℝ} {n : ℕ}
    (ht : MonotoneOn t (Iic n)) (hwidth : t n - t 0 ≤ Real.pi/2)
    (hc : ∀ i < n, c i ∈ Icc 0 1) :
    ‖tangent (t n) - ∑ i ∈ Finset.range n, c i • (tangent (t i.succ)-tangent (t i))‖ ≤ 1 := by
  have h := initial_arc_force_le ht hwidth (c := fun i => 1-c i)
    (fun i hi => ⟨sub_nonneg.2 (hc i hi).2, sub_le_self _ (hc i hi).1⟩)
  simp only [sub_smul, one_smul, Finset.sum_sub_distrib] at h
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => tangent (t i)) n] at h
  convert h using 1
  congr 1
  abel

end Bellman.SO2
