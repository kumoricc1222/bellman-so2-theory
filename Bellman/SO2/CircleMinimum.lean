import Bellman.SO2.Model
import Mathlib.Data.Finset.Max

/-!
# Minima of sums of absolute linear forms on the unit circle

If every form is nonzero at a minimum, both sufficiently small symmetric
tilts preserve all signs. The unnormalized costs then average to the old
cost, while normalizing the two tilted vectors strictly lowers the average.
-/

open Set

namespace Bellman.SO2

noncomputable def absLinearSum {ι : Type*} [Fintype ι] (g : ι → ℂ) (r : ℂ) : ℝ :=
  ∑ i, |dot (g i) r|

theorem absLinearSum_nonneg {ι : Type*} [Fintype ι] (g : ι → ℂ) (r : ℂ) :
    0 ≤ absLinearSum g r :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem absLinearSum_smul {ι : Type*} [Fintype ι] (g : ι → ℂ) {c : ℝ} (hc : 0 ≤ c) (r : ℂ) :
    absLinearSum g (c • r) = c * absLinearSum g r := by
  simp only [absLinearSum, dot_smul, abs_mul, abs_of_nonneg hc, Finset.mul_sum]

private theorem abs_add_sub {x y : ℝ} (h : |y| ≤ |x|) :
    |x + y| + |x - y| = 2 * |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h ⊢
    obtain ⟨hl, hr⟩ := abs_le.mp h
    rw [abs_of_nonneg (by linarith only [hl]), abs_of_nonneg (by linarith only [hr])]
    ring
  · rw [abs_of_neg hx] at h ⊢
    obtain ⟨hl, hr⟩ := abs_le.mp h
    rw [abs_of_nonpos (by linarith only [hr]), abs_of_nonpos (by linarith only [hl])]
    ring

private theorem norm_tilt_sq (t : ℝ) : ‖(1 : ℂ) + t • Complex.I‖ ^ 2 = 1 + t^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul, mul_zero, add_zero, mul_one, zero_add]
  ring

theorem exists_min_absLinearSum_at_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → ℂ) : ∃ r : ℂ, ‖r‖ = 1 ∧ (∃ i, dot (g i) r = 0) ∧
      ∀ u : ℂ, ‖u‖ = 1 → absLinearSum g r ≤ absLinearSum g u := by
  classical
  let f := absLinearSum g
  have hc : Continuous f := continuous_finset_sum _ fun i _ => (continuous_dot (g i)).abs
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨r, hr, hmin⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_isMinOn hne hc.continuousOn
  have hru : ‖r‖ = 1 := by simpa [mem_sphere_iff_norm] using hr
  refine ⟨r, hru, ?_, fun u hu => hmin (by simpa [mem_sphere_iff_norm] using hu)⟩
  by_contra! hz
  let w := Complex.I * r
  let bound (i : ι) := |dot (g i) r| / (|dot (g i) w| + 1)
  have hb (i : ι) : 0 < bound i :=
    div_pos (abs_pos.mpr (hz i)) (by positivity)
  let t := Finset.univ.inf' Finset.univ_nonempty bound
  have ht : 0 < t := (Finset.lt_inf'_iff _).mpr fun i _ => hb i
  have ht' (i : ι) : t ≤ bound i := Finset.inf'_le bound (Finset.mem_univ i)
  have hbound (i : ι) : |t * dot (g i) w| ≤ |dot (g i) r| := by
    rw [abs_mul, abs_of_pos ht]
    have hmul := (le_div_iff₀ (by positivity : 0 < |dot (g i) w| + 1)).mp (ht' i)
    calc
      t * |dot (g i) w| ≤ t * (|dot (g i) w| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) ht.le
      _ ≤ |dot (g i) r| := hmul
  let d := ‖(1 : ℂ) + t • Complex.I‖
  have hd : 1 < d := by
    have hsq : d ^ 2 = 1 + t^2 := norm_tilt_sq _
    have ht2 : 0 < t^2 := by positivity
    apply (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp
    change (1 : ℝ)^2 < d^2
    rw [hsq]
    linarith only [ht2]
  let rp := r + t • w
  let rm := r - t • w
  have hnp : ‖rp‖ = d := by
    have he : rp = ((1 : ℂ) + t • Complex.I) * r := by
      change r + t • (Complex.I * r) = _
      rw [add_mul, one_mul, smul_mul_assoc]
    rw [he, norm_mul, hru, mul_one]
  have hnm : ‖rm‖ = d := by
    have he : rm = ((1 : ℂ) + (-t) • Complex.I) * r := by
      change r - t • (Complex.I * r) = _
      rw [add_mul, one_mul, smul_mul_assoc, neg_smul, sub_eq_add_neg]
    rw [he, norm_mul, hru, mul_one]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(1 : ℂ) + (-t) • Complex.I‖ ^ 2 = ‖(1 : ℂ) + t • Complex.I‖ ^ 2
    rw [norm_tilt_sq, norm_tilt_sq]
    ring
  have hd0 : 0 < d := lt_trans zero_lt_one hd
  let rPlus := (1 / d) • rp
  let rMinus := (1 / d) • rm
  have hp : ‖rPlus‖ = 1 := by
    change ‖(1 / d) • rp‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hnp, div_mul_cancel₀ _ hd0.ne']
  have hm : ‖rMinus‖ = 1 := by
    change ‖(1 / d) • rm‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hnm, div_mul_cancel₀ _ hd0.ne']
  have hsum : f rp + f rm = 2 * f r := by
    change (∑ i, |dot (g i) rp|) + (∑ i, |dot (g i) rm|) = 2 * ∑ i, |dot (g i) r|
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [rp, rm, dot_add, dot_sub, dot_smul]
    exact abs_add_sub (hbound i)
  have hfp : f r ≤ (1 / d) * f rp := by
    have he := hmin (show rPlus ∈ Metric.sphere (0 : ℂ) 1 by simpa [mem_sphere_iff_norm] using hp)
    exact he.trans_eq (absLinearSum_smul g (by positivity) rp)
  have hfm : f r ≤ (1 / d) * f rm := by
    have he := hmin (show rMinus ∈ Metric.sphere (0 : ℂ) 1 by simpa [mem_sphere_iff_norm] using hm)
    exact he.trans_eq (absLinearSum_smul g (by positivity) rm)
  have hfr : 0 < f r := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, Finset.mem_univ _, abs_pos.mpr (hz i)⟩
  have hbad : f r ≤ (1 / d) * f r := by
    linarith only [hfp, hfm, congrArg ((1 / d) * ·) hsum]
  have hd' : 1 / d < 1 := (div_lt_iff₀ hd0).mpr (by simpa using hd)
  exact (not_lt_of_ge hbad) (by simpa using mul_lt_mul_of_pos_right hd' hfr)

end Bellman.SO2
