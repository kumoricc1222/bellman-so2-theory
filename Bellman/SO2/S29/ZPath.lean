import Bellman.SO2.S29.Parameters
import Mathlib.Data.ENNReal.BigOperators

/-! The three equal segments of the atlas's S29 path, with their exact total length. -/

open scoped ENNReal

namespace Bellman.SO2.S29

def rawFirst (z : ℝ) : ℂ := ⟨Q z, 0⟩

noncomputable def hypVector (z : ℝ) : ℂ := ⟨3 * legB z, legA z⟩

noncomputable def rawSecond (z : ℝ) : ℂ := (6 * legB z) • hypVector z

noncomputable def pathScale (z : ℝ) : ℝ := segmentLength z / Q z

noncomputable def firstVector (z : ℝ) : ℂ := pathScale z • rawFirst z

noncomputable def secondVector (z : ℝ) : ℂ := pathScale z • rawSecond z

theorem pathScale_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ pathScale z :=
  div_nonneg (div_nonneg (Real.sqrt_nonneg _) (D_pos hz).le) (Q_pos hz).le

theorem norm_hypVector {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ‖hypVector z‖ = D z := by
  apply (sq_eq_sq₀ (norm_nonneg _) (D_pos hz0).le).mp
  rw [Complex.sq_norm, Complex.normSq_apply, D_sq hz0]
  change (3 * legB z) * (3 * legB z) + legA z * legA z = Q z
  have ha := legA_sq hz1
  have hb := legB_sq hz0
  unfold Q
  nlinarith only [ha, hb]

theorem rawFirst_as_real (z : ℝ) : rawFirst z = (Q z : ℂ) := rfl

theorem rawSecond_coords (z : ℝ) :
    rawSecond z = ⟨18 * legB z ^ 2, 6 * legA z * legB z⟩ := by
  apply Complex.ext <;>
    simp only [rawSecond, hypVector, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

theorem norm_firstVector {z : ℝ} (hz : 0 ≤ z) :
    ‖firstVector z‖ = segmentLength z := by
  rw [firstVector, norm_smul, rawFirst_as_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (pathScale_nonneg hz), abs_of_pos (Q_pos hz), pathScale,
    div_mul_cancel₀ _ (Q_pos hz).ne']

theorem norm_second_sub_first {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ‖secondVector z - firstVector z‖ = segmentLength z := by
  have hnorm : ‖rawSecond z - rawFirst z‖ = Q z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Q_pos hz0).le).mp
    rw [Complex.sq_norm, Complex.normSq_apply, rawSecond_coords, rawFirst]
    simp only [Complex.sub_re, Complex.sub_im, sub_zero]
    calc
      _ = (18 * legB z^2 - Q z)^2 + 36 * legA z^2 * legB z^2 := by ring
      _ = Q z^2 := by rw [legA_sq hz1, legB_sq hz0]; unfold Q; ring
  rw [secondVector, firstVector, ← smul_sub, norm_smul, hnorm, Real.norm_eq_abs,
    abs_of_nonneg (pathScale_nonneg hz0), pathScale, div_mul_cancel₀ _ (Q_pos hz0).ne']

private def clamp01 (x : ℝ) : ℝ := min (max x 0) 1

private theorem clamp_monotone : Monotone clamp01 :=
  fun _ _ h => min_le_min (max_le_max h le_rfl) le_rfl

private theorem clamp_sum (x : ℝ) (h0 : 0 ≤ x) (h3 : x ≤ 3) :
    clamp01 x + clamp01 (x - 1) + clamp01 (x - 2) = x := by
  unfold clamp01
  by_cases h1 : x ≤ 1
  · rw [max_eq_left h0, min_eq_left h1, max_eq_right (by linarith only [h1]),
      max_eq_right (by linarith only [h1])]
    norm_num
  · by_cases h2 : x ≤ 2
    · rw [max_eq_left h0, min_eq_right (by linarith only [h1]),
        max_eq_left (by linarith only [h1]), min_eq_left (by linarith only [h2]),
        max_eq_right (by linarith only [h2])]
      norm_num
    · rw [max_eq_left h0, min_eq_right (by linarith only [h2]),
        max_eq_left (by linarith only [h2]), min_eq_right (by linarith only [h2]),
        max_eq_left (by linarith only [h2]), min_eq_left (by linarith only [h3])]
      ring

/-- Linear traversal of 0, u, v, u+v on three equal parameter intervals. -/
noncomputable def zPath (z : ℝ) : Curve where
  toFun t := clamp01 (3 * (t : ℝ)) • firstVector z
    + clamp01 (3 * (t : ℝ) - 1) • (secondVector z - firstVector z)
    + clamp01 (3 * (t : ℝ) - 2) • firstVector z
  continuous_toFun := by unfold clamp01; fun_prop

private theorem dist_zPath_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    {s t : unitInterval} (hst : s ≤ t) :
    dist (zPath z t) (zPath z s) ≤ (3 * segmentLength z) * ((t : ℝ) - (s : ℝ)) := by
  let u := firstVector z
  let v := secondVector z - firstVector z
  let x : ℝ := 3 * (s : ℝ)
  let y : ℝ := 3 * (t : ℝ)
  have hxy : x ≤ y := by dsimp [x, y]; exact mul_le_mul_of_nonneg_left hst (by norm_num)
  have h₀ := sub_nonneg.mpr (clamp_monotone hxy)
  have h₁ := sub_nonneg.mpr (clamp_monotone (sub_le_sub_right hxy 1))
  have h₂ := sub_nonneg.mpr (clamp_monotone (sub_le_sub_right hxy 2))
  have hs : clamp01 x + clamp01 (x - 1) + clamp01 (x - 2) = x :=
    clamp_sum _ (by dsimp [x]; have := s.2.1; positivity) (by dsimp [x]; linarith [s.2.2])
  have ht : clamp01 y + clamp01 (y - 1) + clamp01 (y - 2) = y :=
    clamp_sum _ (by dsimp [y]; have := t.2.1; positivity) (by dsimp [y]; linarith [t.2.2])
  have hstep : zPath z t - zPath z s =
      (clamp01 y - clamp01 x) • u + (clamp01 (y - 1) - clamp01 (x - 1)) • v
        + (clamp01 (y - 2) - clamp01 (x - 2)) • u := by
    change
      (clamp01 y • u + clamp01 (y - 1) • v + clamp01 (y - 2) • u) -
      (clamp01 x • u + clamp01 (x - 1) • v + clamp01 (x - 2) • u) = _
    simp only [sub_smul]
    abel
  have hlen : ‖u‖ = segmentLength z := norm_firstVector hz0
  have hmid : ‖v‖ = segmentLength z := norm_second_sub_first hz0 hz1
  rw [dist_eq_norm, hstep]
  refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg h₀, abs_of_nonneg h₁, abs_of_nonneg h₂, hlen, hmid]
  have heq :
      (clamp01 y - clamp01 x) + (clamp01 (y - 1) - clamp01 (x - 1))
        + (clamp01 (y - 2) - clamp01 (x - 2)) = y - x := by linarith only [hs, ht]
  linear_combination (segmentLength z) * heq

private noncomputable def sampleTime (i : ℕ) : unitInterval :=
  ⟨(min i 3 : ℕ) / (3 : ℝ), by
    have h : ((min i 3 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast min_le_right i 3
    exact ⟨by positivity, by linarith only [h]⟩⟩

private theorem sampleTime_monotone : Monotone sampleTime := by
  intro i j h
  change ((min i 3 : ℕ) : ℝ) / 3 ≤ ((min j 3 : ℕ) : ℝ) / 3
  exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_min h (le_refl 3)) (by norm_num)

private theorem zPath_sample_zero (z : ℝ) : zPath z (sampleTime 0) = 0 := by
  norm_num [zPath, sampleTime, clamp01, min_def, max_def]

private theorem zPath_sample_one (z : ℝ) : zPath z (sampleTime 1) = firstVector z := by
  norm_num [zPath, sampleTime, clamp01, min_def, max_def]

private theorem zPath_sample_two (z : ℝ) : zPath z (sampleTime 2) = secondVector z := by
  norm_num [zPath, sampleTime, clamp01, min_def, max_def]

private theorem zPath_sample_three (z : ℝ) :
    zPath z (sampleTime 3) = firstVector z + secondVector z := by
  norm_num [zPath, sampleTime, clamp01, min_def, max_def]
  abel

theorem vertices_subset_zPath (z : ℝ) :
    ({0, firstVector z, secondVector z, firstVector z + secondVector z} : Set ℂ) ⊆
      Set.range (zPath z) := by
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨sampleTime 0, zPath_sample_zero _⟩
  · exact ⟨sampleTime 1, zPath_sample_one _⟩
  · exact ⟨sampleTime 2, zPath_sample_two _⟩
  · exact ⟨sampleTime 3, zPath_sample_three _⟩

theorem length_zPath {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    length (zPath z) = ENNReal.ofReal (3 * segmentLength z) := by
  have hc : 0 ≤ 3 * segmentLength z := mul_nonneg (by norm_num)
    (div_nonneg (Real.sqrt_nonneg _) (D_pos hz0).le)
  apply le_antisymm
  · unfold length eVariationOn
    apply iSup_le
    rintro ⟨n, t, ht, _⟩
    simp only [edist_dist]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ i ∈ Finset.range n, (3 * segmentLength z) * ((t (i + 1) : ℝ) - (t i : ℝ)) :=
        Finset.sum_le_sum fun i _ => dist_zPath_le hz0 hz1 (ht (Nat.le_succ i))
      _ = (3 * segmentLength z) * ((t n : ℝ) - (t 0 : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => (t i : ℝ))]
      _ ≤ 3 * segmentLength z := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (show (t n : ℝ) - (t 0 : ℝ) ≤ 1 by
            linarith [(t n).2.2, (t 0).2.1]) hc
  · have h := partition_le_length (zPath z) 3 sampleTime_monotone
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
      zPath_sample_zero, zPath_sample_one, zPath_sample_two, zPath_sample_three,
      edist_dist, dist_eq_norm, sub_zero, add_sub_cancel_right, norm_firstVector hz0,
      norm_second_sub_first hz0 hz1] at h
    have hl : 0 ≤ segmentLength z := div_nonneg (Real.sqrt_nonneg _) (D_pos hz0).le
    rw [← ENNReal.ofReal_add hl hl, ← ENNReal.ofReal_add (add_nonneg hl hl) hl] at h
    have he : segmentLength z + segmentLength z + segmentLength z = 3 * segmentLength z := by ring
    rwa [he] at h

end Bellman.SO2.S29
