import Bellman.SO2.S26.Parameters
import Mathlib.Data.ENNReal.BigOperators

/-!
# The S26 three-segment Z path and exact length

Direct translation of the S26 candidate (`0 → V → D - V → D`) from
`atlas_2026_11_02/upper_manual.md`, together with its vector force-balance
identities and exact length `2 * A0 + B0` via arc-length parameterization.
-/

open scoped ENNReal

namespace Bellman.SO2.S26

noncomputable def diag (z : ℝ) : ℂ := ⟨-legA z, legB z⟩

theorem norm_diag {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : ‖diag z‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply, one_pow]
  change (-legA z) * (-legA z) + legB z * legB z = 1
  nlinarith only [legs_sq hz0 hz1]

noncomputable def endpointD (z y : ℝ) : ℂ := ⟨y - legA z, legB z⟩

noncomputable def vertexV (z y : ℝ) : ℂ :=
  ⟨z * y - legA z * d z, legB z * (legA z * y + d z)⟩

noncomputable def secondVertex (z y : ℝ) : ℂ :=
  endpointD z y - vertexV z y

noncomputable def middleStep (z y : ℝ) : ℂ :=
  secondVertex z y - vertexV z y

theorem vertexV_eq_mul_diag {z : ℝ} (hz0 : 0 ≤ z) (_ : z ≤ 1) (y : ℝ) :
    vertexV z y = ⟨d z, -(legB z * y)⟩ * diag z := by
  have hb := legB_sq hz0
  apply Complex.ext
  · simp only [vertexV, diag, Complex.mul_re]
    linear_combination -y * hb
  · simp only [vertexV, diag, Complex.mul_im]
    ring

theorem secondVertex_eq_smul_diag {z : ℝ} (_ : 0 ≤ z) (hz1 : z ≤ 1) (y : ℝ) :
    secondVertex z y = (legA z * (1 - y)) • diag z := by
  have ha := legA_sq hz1
  apply Complex.ext
  · simp only [secondVertex, endpointD, vertexV, diag, Complex.sub_re, Complex.smul_re, smul_eq_mul]
    unfold d
    linear_combination -y * ha
  · simp only [secondVertex, endpointD, vertexV, diag, Complex.sub_im, Complex.smul_im, smul_eq_mul]
    unfold d
    ring

theorem norm_vertexV {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (y : ℝ) :
    ‖vertexV z y‖ = A0 z y := by
  rw [vertexV_eq_mul_diag hz0 hz1 y, norm_mul, norm_diag hz0 hz1, mul_one]
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  change ‖(⟨d z, -(legB z * y)⟩ : ℂ)‖ ^ 2 = Real.sqrt (z * y ^ 2 + d z ^ 2) ^ 2
  rw [Complex.sq_norm, Complex.normSq_apply, Real.sq_sqrt (by positivity)]
  change d z * d z + -(legB z * y) * -(legB z * y) = z * y ^ 2 + d z ^ 2
  linear_combination y ^ 2 * legB_sq hz0

theorem norm_middleStep {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (y : ℝ) :
    ‖middleStep z y‖ = B0 z y := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  change ‖middleStep z y‖ ^ 2 = Real.sqrt ((y - legA z * k z) ^ 2 + z * k z ^ 2) ^ 2
  rw [Complex.sq_norm, Complex.normSq_apply, Real.sq_sqrt (by positivity)]
  simp only [middleStep, secondVertex, endpointD, vertexV, d, k, Complex.sub_re, Complex.sub_im]
  have ha := legA_sq hz1
  have hb := legB_sq hz0
  have hz_eq : z = 1 - legA z ^ 2 := by linarith only [ha]
  set a := legA z
  calc
    (y - a - (z * y - a * (1 - a)) - (z * y - a * (1 - a))) *
        (y - a - (z * y - a * (1 - a)) - (z * y - a * (1 - a))) +
      (legB z - legB z * (a * y + (1 - a)) - legB z * (a * y + (1 - a))) *
        (legB z - legB z * (a * y + (1 - a)) - legB z * (a * y + (1 - a)))
      = (y - a - 2 * z * y + 2 * a - 2 * a ^ 2) ^ 2 +
          legB z ^ 2 * (1 - 2 * a * y - 2 + 2 * a) ^ 2 := by ring
    _ = (y - a - 2 * (1 - a ^ 2) * y + 2 * a - 2 * a ^ 2) ^ 2 +
          (1 - a ^ 2) * (1 - 2 * a * y - 2 + 2 * a) ^ 2 := by rw [hb, hz_eq]
    _ = (y - a * (2 * a - 1)) ^ 2 + (1 - a ^ 2) * (2 * a - 1) ^ 2 := by ring
    _ = (y - a * (2 * a - 1)) ^ 2 + z * (2 * a - 1) ^ 2 := by rw [← hz_eq]

theorem dot_normal_vertexV {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (y : ℝ) :
    dot (normal (legA z) (legB z)) (vertexV z y) = legB z * y := by
  have h1 := legs_sq hz0 hz1
  have hb := legB_sq hz0
  unfold dot normal vertexV
  simp only
  calc
    legB z * (z * y - legA z * d z) + legA z * (legB z * (legA z * y + d z))
      = legB z * y * (legA z ^ 2 + z) := by ring
    _ = legB z * y * (legA z ^ 2 + legB z ^ 2) := by rw [hb]
    _ = legB z * y := by rw [h1, mul_one]

theorem dot_normal_endpointD (z y : ℝ) :
    dot (normal (legA z) (legB z)) (endpointD z y) = legB z * y := by
  unfold dot normal endpointD
  simp only
  ring

theorem dot_normal_secondVertex {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (y : ℝ) :
    dot (normal (legA z) (legB z)) (secondVertex z y) = 0 := by
  rw [secondVertex, dot_sub, dot_normal_endpointD, dot_normal_vertexV hz0 hz1, sub_self]

private def clampLen (L s : ℝ) : ℝ := min (max s 0) L

private theorem clampLen_monotone (L : ℝ) : Monotone (clampLen L) :=
  fun _ _ h => min_le_min (max_le_max h le_rfl) le_rfl

private theorem clampLen_sum {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs0 : 0 ≤ s) (hsL : s ≤ 2 * a + b) :
    clampLen a s + clampLen b (s - a) + clampLen a (s - a - b) = s := by
  unfold clampLen
  by_cases h1 : s ≤ a
  · rw [max_eq_left hs0, min_eq_left h1, max_eq_right (by linarith only [h1]),
      min_eq_left hb, max_eq_right (by linarith only [h1, hb]), min_eq_left ha]
    ring
  · by_cases h2 : s ≤ a + b
    · rw [max_eq_left hs0, min_eq_right (by linarith only [h1]),
        max_eq_left (by linarith only [h1]), min_eq_left (by linarith only [h2]),
        max_eq_right (by linarith only [h2]), min_eq_left ha]
      ring
    · rw [max_eq_left hs0, min_eq_right (by linarith only [h1]),
        max_eq_left (by linarith only [h1]), min_eq_right (by linarith only [h2]),
        max_eq_left (by linarith only [h2]), min_eq_left (by linarith only [hsL])]
      ring

noncomputable def totalLength (z : ℝ) : ℝ :=
  2 * A0 z (yRoot z) + B0 z (yRoot z)

/-- Arc-length parameterized traversal `0 → V → D - V → D` with constant speed `totalLength z`. -/
noncomputable def zPath (z : ℝ) : Curve where
  toFun t :=
    let a0 := A0 z (yRoot z)
    let b0 := B0 z (yRoot z)
    let s := (2 * a0 + b0) * (t : ℝ)
    (clampLen a0 s / a0) • vertexV z (yRoot z)
      + (clampLen b0 (s - a0) / b0) • middleStep z (yRoot z)
      + (clampLen a0 (s - a0 - b0) / a0) • vertexV z (yRoot z)
  continuous_toFun := by unfold clampLen; fun_prop

private theorem dist_zPath_le {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4)
    {s t : unitInterval} (hst : s ≤ t) :
    dist (zPath z t) (zPath z s) ≤ totalLength z * ((t : ℝ) - (s : ℝ)) := by
  let a0 := A0 z (yRoot z)
  let b0 := B0 z (yRoot z)
  let L := 2 * a0 + b0
  have ha0 : 0 < a0 := A0_pos hz0 (by linarith only [hz1]) _
  have hb0 : 0 < b0 := B0_pos hz0 hz1 _
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let u := vertexV z (yRoot z)
  let v := middleStep z (yRoot z)
  let x : ℝ := L * (s : ℝ)
  let y : ℝ := L * (t : ℝ)
  have hxy : x ≤ y := mul_le_mul_of_nonneg_left hst hL
  have h0 : 0 ≤ (clampLen a0 y - clampLen a0 x) / a0 :=
    div_nonneg (sub_nonneg.mpr (clampLen_monotone a0 hxy)) ha0.le
  have h1 : 0 ≤ (clampLen b0 (y - a0) - clampLen b0 (x - a0)) / b0 :=
    div_nonneg (sub_nonneg.mpr (clampLen_monotone b0 (sub_le_sub_right hxy a0))) hb0.le
  have h2 : 0 ≤ (clampLen a0 (y - a0 - b0) - clampLen a0 (x - a0 - b0)) / a0 :=
    div_nonneg (sub_nonneg.mpr (clampLen_monotone a0 (sub_le_sub_right (sub_le_sub_right hxy a0) b0))) ha0.le
  have hsx : clampLen a0 x + clampLen b0 (x - a0) + clampLen a0 (x - a0 - b0) = x :=
    clampLen_sum ha0.le hb0.le (mul_nonneg hL s.2.1)
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left s.2.2 hL)
  have hty : clampLen a0 y + clampLen b0 (y - a0) + clampLen a0 (y - a0 - b0) = y :=
    clampLen_sum ha0.le hb0.le (mul_nonneg hL t.2.1)
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left t.2.2 hL)
  have hstep : zPath z t - zPath z s =
      ((clampLen a0 y - clampLen a0 x) / a0) • u
        + ((clampLen b0 (y - a0) - clampLen b0 (x - a0)) / b0) • v
        + ((clampLen a0 (y - a0 - b0) - clampLen a0 (x - a0 - b0)) / a0) • u := by
    change
      ((clampLen a0 y / a0) • u + (clampLen b0 (y - a0) / b0) • v
          + (clampLen a0 (y - a0 - b0) / a0) • u) -
        ((clampLen a0 x / a0) • u + (clampLen b0 (x - a0) / b0) • v
          + (clampLen a0 (x - a0 - b0) / a0) • u) = _
    simp only [sub_div, sub_smul]
    abel
  have hnorm_u : ‖u‖ = a0 := norm_vertexV hz0.le (by linarith only [hz1]) _
  have hnorm_v : ‖v‖ = b0 := norm_middleStep hz0.le (by linarith only [hz1]) _
  rw [dist_eq_norm, hstep]
  refine (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2, hnorm_u, hnorm_v,
    div_mul_cancel₀ _ ha0.ne', div_mul_cancel₀ _ hb0.ne', div_mul_cancel₀ _ ha0.ne']
  change _ ≤ L * ((t : ℝ) - (s : ℝ))
  have heq : (clampLen a0 y - clampLen a0 x) + (clampLen b0 (y - a0) - clampLen b0 (x - a0)) +
      (clampLen a0 (y - a0 - b0) - clampLen a0 (x - a0 - b0)) = y - x := by
    linarith only [hsx, hty]
  rw [heq]
  dsimp [x, y]
  ring_nf
  rfl

private noncomputable def bp (z : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => A0 z (yRoot z) / totalLength z
  | 2 => (A0 z (yRoot z) + B0 z (yRoot z)) / totalLength z
  | _ => 1

private noncomputable def sampleTime {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) (i : ℕ) :
    unitInterval :=
  ⟨bp z i, by
    have ha0 := (A0_pos hz0 (by linarith only [hz1]) (yRoot z)).le
    have hb0 := (B0_pos hz0 hz1 (yRoot z)).le
    have hL : 0 < totalLength z := by
      unfold totalLength
      linarith only [A0_pos hz0 (by linarith only [hz1]) (yRoot z), B0_pos hz0 hz1 (yRoot z)]
    rcases i with _ | _ | _ | i <;> simp only [bp]
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨div_nonneg ha0 hL.le, (div_le_one hL).mpr (by unfold totalLength; linarith)⟩
    · exact ⟨div_nonneg (add_nonneg ha0 hb0) hL.le,
        (div_le_one hL).mpr (by unfold totalLength; linarith)⟩
    · exact ⟨zero_le_one, le_rfl⟩⟩

private theorem sampleTime_monotone {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) :
    Monotone (sampleTime hz0 hz1) := by
  have ha0 := (A0_pos hz0 (by linarith only [hz1]) (yRoot z)).le
  have hb0 := (B0_pos hz0 hz1 (yRoot z)).le
  have hL : 0 < totalLength z := by
    unfold totalLength
    linarith only [A0_pos hz0 (by linarith only [hz1]) (yRoot z), B0_pos hz0 hz1 (yRoot z)]
  have h01 : bp z 0 ≤ bp z 1 := by unfold bp; exact div_nonneg ha0 hL.le
  have h12 : bp z 1 ≤ bp z 2 := by
    unfold bp
    exact div_le_div_of_nonneg_right (by linarith) hL.le
  have h23 : bp z 2 ≤ bp z 3 := by
    unfold bp
    exact (div_le_one hL).mpr (by unfold totalLength; linarith)
  intro i j hij
  change bp z i ≤ bp z j
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j
  · rfl
  · exact h01
  · exact h01.trans h12
  · exact (h01.trans h12).trans h23
  · omega
  · rfl
  · exact h12
  · exact h12.trans h23
  · omega
  · omega
  · rfl
  · exact h23
  · omega
  · omega
  · omega
  · rfl

private theorem zPath_sample_zero {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) :
    zPath z (sampleTime hz0 hz1 0) = 0 := by
  have ha0 := (A0_pos hz0 (by linarith only [hz1]) (yRoot z)).le
  have hb0 := (B0_pos hz0 hz1 (yRoot z)).le
  simp [zPath, sampleTime, bp, clampLen, max_eq_right (neg_nonpos.mpr ha0),
    max_eq_right (show -A0 z (yRoot z) - B0 z (yRoot z) ≤ 0 by linarith),
    min_eq_left ha0, min_eq_left hb0]

private theorem zPath_sample_one {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) :
    zPath z (sampleTime hz0 hz1 1) = vertexV z (yRoot z) := by
  have ha0 := A0_pos hz0 (by linarith only [hz1]) (yRoot z)
  have hb0 := B0_pos hz0 hz1 (yRoot z)
  have hL : 2 * A0 z (yRoot z) + B0 z (yRoot z) ≠ 0 := by linarith
  have hs : (2 * A0 z (yRoot z) + B0 z (yRoot z)) * (A0 z (yRoot z) / totalLength z) =
      A0 z (yRoot z) := by
    unfold totalLength; field_simp [hL]
  simp only [zPath, sampleTime, bp, ContinuousMap.coe_mk]
  rw [hs]
  simp [clampLen, ha0.le, hb0.le, ha0.ne']

private theorem zPath_sample_two {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) :
    zPath z (sampleTime hz0 hz1 2) = secondVertex z (yRoot z) := by
  have ha0 := A0_pos hz0 (by linarith only [hz1]) (yRoot z)
  have hb0 := B0_pos hz0 hz1 (yRoot z)
  have hL : 2 * A0 z (yRoot z) + B0 z (yRoot z) ≠ 0 := by linarith
  have hs : (2 * A0 z (yRoot z) + B0 z (yRoot z)) *
      ((A0 z (yRoot z) + B0 z (yRoot z)) / totalLength z) =
      A0 z (yRoot z) + B0 z (yRoot z) := by
    unfold totalLength; field_simp [hL]
  simp only [zPath, sampleTime, bp, ContinuousMap.coe_mk]
  rw [hs]
  have h1 : clampLen (A0 z (yRoot z)) (A0 z (yRoot z) + B0 z (yRoot z)) = A0 z (yRoot z) := by
    unfold clampLen
    rw [max_eq_left (by linarith [ha0, hb0]), min_eq_right (by linarith [hb0])]
  have h2 : clampLen (B0 z (yRoot z)) (A0 z (yRoot z) + B0 z (yRoot z) - A0 z (yRoot z)) =
      B0 z (yRoot z) := by
    unfold clampLen
    rw [add_sub_cancel_left, max_eq_left hb0.le, min_eq_right le_rfl]
  have h3 : clampLen (A0 z (yRoot z))
      (A0 z (yRoot z) + B0 z (yRoot z) - A0 z (yRoot z) - B0 z (yRoot z)) = 0 := by
    unfold clampLen
    rw [show A0 z (yRoot z) + B0 z (yRoot z) - A0 z (yRoot z) - B0 z (yRoot z) = 0 by ring]
    simp [ha0.le]
  rw [h1, h2, h3, div_self ha0.ne', div_self hb0.ne', zero_div, one_smul, one_smul, zero_smul,
    add_zero]
  unfold middleStep
  abel

private theorem zPath_sample_three {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) :
    zPath z (sampleTime hz0 hz1 3) = endpointD z (yRoot z) := by
  have ha0 := A0_pos hz0 (by linarith only [hz1]) (yRoot z)
  have hb0 := B0_pos hz0 hz1 (yRoot z)
  simp only [zPath, sampleTime, bp, ContinuousMap.coe_mk, mul_one]
  have h1 : clampLen (A0 z (yRoot z)) (2 * A0 z (yRoot z) + B0 z (yRoot z)) =
      A0 z (yRoot z) := by
    unfold clampLen
    rw [max_eq_left (by linarith [ha0, hb0]), min_eq_right (by linarith [ha0, hb0])]
  have h2 : clampLen (B0 z (yRoot z)) (2 * A0 z (yRoot z) + B0 z (yRoot z) - A0 z (yRoot z)) =
      B0 z (yRoot z) := by
    unfold clampLen
    rw [max_eq_left (by linarith [ha0, hb0]), min_eq_right (by linarith [ha0])]
  have h3 : clampLen (A0 z (yRoot z))
      (2 * A0 z (yRoot z) + B0 z (yRoot z) - A0 z (yRoot z) - B0 z (yRoot z)) =
      A0 z (yRoot z) := by
    unfold clampLen
    rw [show 2 * A0 z (yRoot z) + B0 z (yRoot z) - A0 z (yRoot z) - B0 z (yRoot z) =
      A0 z (yRoot z) by ring, max_eq_left ha0.le, min_eq_right le_rfl]
  rw [h1, h2, h3, div_self ha0.ne', div_self hb0.ne', one_smul, one_smul]
  unfold middleStep secondVertex
  abel

theorem vertices_subset_zPath {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) :
    ({0, vertexV z (yRoot z), secondVertex z (yRoot z), endpointD z (yRoot z)} : Set ℂ) ⊆
      Set.range (zPath z) := by
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨sampleTime hz0 hz1 0, zPath_sample_zero hz0 hz1⟩
  · exact ⟨sampleTime hz0 hz1 1, zPath_sample_one hz0 hz1⟩
  · exact ⟨sampleTime hz0 hz1 2, zPath_sample_two hz0 hz1⟩
  · exact ⟨sampleTime hz0 hz1 3, zPath_sample_three hz0 hz1⟩

theorem length_zPath {z : ℝ} (hz0 : 0 < z) (hz1 : z < 3 / 4) :
    length (zPath z) = ENNReal.ofReal (totalLength z) := by
  have ha0 := (A0_pos hz0 (by linarith only [hz1]) (yRoot z)).le
  have hb0 := (B0_pos hz0 hz1 (yRoot z)).le
  have hL : 0 ≤ totalLength z := by unfold totalLength; linarith
  apply le_antisymm
  · unfold length eVariationOn
    apply iSup_le
    rintro ⟨n, t, ht, _⟩
    simp only [edist_dist]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ i ∈ Finset.range n, totalLength z * ((t (i + 1) : ℝ) - (t i : ℝ)) :=
        Finset.sum_le_sum fun i _ => dist_zPath_le hz0 hz1 (ht (Nat.le_succ i))
      _ = totalLength z * ((t n : ℝ) - (t 0 : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => (t i : ℝ))]
      _ ≤ totalLength z := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (show (t n : ℝ) - (t 0 : ℝ) ≤ 1 by
            linarith [(t n).2.2, (t 0).2.1]) hL
  · have h := partition_le_length (zPath z) 3 (sampleTime_monotone hz0 hz1)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
      zPath_sample_zero hz0 hz1, zPath_sample_one hz0 hz1, zPath_sample_two hz0 hz1,
      zPath_sample_three hz0 hz1, edist_dist, dist_eq_norm, sub_zero] at h
    have h21 : secondVertex z (yRoot z) - vertexV z (yRoot z) = middleStep z (yRoot z) := rfl
    have h32 : endpointD z (yRoot z) - secondVertex z (yRoot z) = vertexV z (yRoot z) := by
      unfold secondVertex; abel
    rw [h21, h32, norm_vertexV hz0.le (by linarith only [hz1]),
      norm_middleStep hz0.le (by linarith only [hz1])] at h
    rw [← ENNReal.ofReal_add ha0 hb0, ← ENNReal.ofReal_add (add_nonneg ha0 hb0) ha0] at h
    have he : A0 z (yRoot z) + B0 z (yRoot z) + A0 z (yRoot z) = totalLength z := by
      unfold totalLength; ring
    rwa [he] at h

end Bellman.SO2.S26
