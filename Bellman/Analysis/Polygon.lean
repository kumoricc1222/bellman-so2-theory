import Bellman.SO2.Model
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.HausdorffDistance

open scoped Pointwise
open Set
namespace Bellman.Analysis

private def ramp (x : ℝ) (i : ℕ) : ℝ := min 1 (max 0 (x - i))

private theorem ramp_before {x : ℝ} {i k : ℕ} (hik : i < k) (hk : (k : ℝ) ≤ x) :
    ramp x i = 1 := by
  have hi : (i : ℝ) + 1 ≤ x := le_trans (by exact_mod_cast hik) hk
  simp only [ramp, min_eq_left_iff]
  exact le_max_of_le_right (by linarith)

private theorem ramp_after {x : ℝ} {i k : ℕ} (hik : k < i) (hk : x ≤ (k : ℝ) + 1) :
    ramp x i = 0 := by
  have hi : (k : ℝ) + 1 ≤ i := by exact_mod_cast hik
  rw [ramp, max_eq_left (by linarith), min_eq_right (by norm_num)]

private theorem ramp_at {x : ℝ} {k : ℕ} (h0 : (k : ℝ) ≤ x) (h1 : x ≤ (k : ℝ) + 1) :
    ramp x k = x - k := by
  rw [ramp, max_eq_right (by linarith), min_eq_right (by linarith)]

private theorem ramp_sum (p : ℕ → ℂ) {x : ℝ} {k N : ℕ}
    (hk : k < N) (h0 : (k : ℝ) ≤ x) (h1 : x ≤ (k : ℝ) + 1) :
    p 0 + (∑ i ∈ Finset.range N, ramp x i • (p (i+1) - p i)) =
      p k + (x-k) • (p (k+1) - p k) := by
  have he : (∑ i ∈ Finset.range N, ramp x i • (p (i+1) - p i)) =
      ∑ i ∈ Finset.range (k+1), ramp x i • (p (i+1) - p i) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi hnot
    have hki : k < i := by simp only [Finset.mem_range, not_lt] at hnot; omega
    rw [ramp_after hki h1, zero_smul]
  rw [he, Finset.sum_range_succ, ramp_at h0 h1]
  have ht : (∑ i ∈ Finset.range k, ramp x i • (p (i+1) - p i)) = p k - p 0 := by
    calc
      _ = ∑ i ∈ Finset.range k, (p (i+1) - p i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [ramp_before (Finset.mem_range.mp hi) h0, one_smul]
      _ = _ := by simpa using Finset.sum_range_sub p k
  rw [ht]
  abel

noncomputable def polygon (p : ℕ → ℂ) (N : ℕ) (t : unitInterval) : ℂ :=
  p 0 + ∑ i ∈ Finset.range N, ramp ((N : ℝ) * t) i • (p (i+1) - p i)

theorem continuous_polygon (p : ℕ → ℂ) (N : ℕ) : Continuous (polygon p N) := by
  unfold polygon ramp
  fun_prop

theorem polygon_cell (p : ℕ → ℂ) {N k : ℕ} (hk : k < N) (t : unitInterval)
    (h0 : (k : ℝ) ≤ N * (t : ℝ)) (h1 : (N : ℝ) * t ≤ k + 1) :
    polygon p N t = p k + ((N : ℝ) * t - k) • (p (k+1) - p k) :=
  ramp_sum p hk h0 h1

theorem polygon_cell_near (p : ℕ → ℂ) {N k : ℕ} (hk : k < N) (t : unitInterval)
    (h0 : (k : ℝ) ≤ N * (t : ℝ)) (h1 : (N : ℝ) * t ≤ k + 1)
    {z : ℂ} {ε : ℝ} (ha : dist (p k) z ≤ ε) (hb : dist (p (k+1)) z ≤ ε) :
    dist (polygon p N t) z ≤ ε := by
  rw [polygon_cell p hk t h0 h1]
  let c := (N : ℝ) * t - k
  have hc : 0 ≤ c := sub_nonneg.mpr h0
  have hc' : c ≤ 1 := by dsimp [c]; linarith
  have he : p k + c • (p (k+1) - p k) = (1-c) • p k + c • p (k+1) := by
    simp only [sub_smul, one_smul, smul_sub]
    abel
  change dist (p k + c • (p (k+1) - p k)) z ≤ ε
  rw [he]
  exact (convex_closedBall z ε (Metric.mem_closedBall.mpr ha)
    (Metric.mem_closedBall.mpr hb) (sub_nonneg.mpr hc') hc
    (by ring : (1-c) + c = 1) : _ ∈ Metric.closedBall z ε)

private theorem hull_near {s t : Set ℂ} {ε : ℝ}
    (h : ∀ x ∈ s, ∃ y ∈ t, dist x y ≤ ε) :
    ∀ x ∈ convexHull ℝ s, ∃ y ∈ convexHull ℝ t, dist x y ≤ ε := by
  have hs : s ⊆ convexHull ℝ t + Metric.closedBall (0 : ℂ) ε := by
    intro x hx
    obtain ⟨y, hy, hd⟩ := h x hx
    refine Set.mem_add.mpr ⟨y, subset_convexHull ℝ t hy, x-y, ?_, by abel⟩
    simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm] using hd
  have hh := convexHull_min hs ((convex_convexHull ℝ t).add (convex_closedBall (0 : ℂ) ε))
  intro x hx
  obtain ⟨y, hy, d, hd, he⟩ := Set.mem_add.mp (hh hx)
  refine ⟨y, hy, ?_⟩
  rw [← he, dist_eq_norm]
  simpa [Metric.mem_closedBall, dist_zero_right] using hd

theorem hausdorff_hull_le {s t : Set ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hst : ∀ x ∈ s, ∃ y ∈ t, dist x y ≤ ε)
    (hts : ∀ y ∈ t, ∃ x ∈ s, dist y x ≤ ε) :
    Metric.hausdorffDist (convexHull ℝ s) (convexHull ℝ t) ≤ ε :=
  Metric.hausdorffDist_le_of_mem_dist hε (hull_near hst) (hull_near hts)

noncomputable def gridNode (N i : ℕ) : unitInterval :=
  ⟨min ((i : ℝ) / N) 1, ⟨le_min (by positivity) (by norm_num), min_le_right _ _⟩⟩

private theorem cell_exists {N : ℕ} (hN : 0 < N) (t : unitInterval) :
    ∃ k < N, (k : ℝ) ≤ N * (t : ℝ) ∧ (N : ℝ) * t ≤ (k : ℝ) + 1 := by
  let x : ℝ := N * (t : ℝ)
  have hx : 0 ≤ x := mul_nonneg (by positivity) t.property.1
  have hx' : x ≤ N := by
    simpa [x] using mul_le_mul_of_nonneg_left t.property.2 (show (0 : ℝ) ≤ N by positivity)
  let k := min ⌊x⌋₊ (N-1)
  have hk : k < N := (min_le_right _ _).trans_lt (by omega)
  have h0 : (k : ℝ) ≤ x :=
    (by exact_mod_cast (min_le_left ⌊x⌋₊ (N-1)) : (k : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx)
  have h1 : x ≤ (k : ℝ) + 1 := by
    by_cases hh : ⌊x⌋₊ ≤ N-1
    · simpa [k, min_eq_left hh] using (Nat.lt_floor_add_one x).le
    · have he : k = N-1 := min_eq_right (le_of_not_ge hh)
      rw [he]
      have : ((N-1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast (show N-1+1=N by omega)
      linarith
  exact ⟨k, hk, h0, h1⟩

private theorem node_near {N k : ℕ} (hN : 0 < N) (hk : k < N) (t : unitInterval)
    (h0 : (k : ℝ) ≤ N * (t : ℝ)) (h1 : (N : ℝ) * t ≤ (k : ℝ) + 1) :
    dist (gridNode N k) t ≤ 1 / N ∧ dist (gridNode N (k+1)) t ≤ 1 / N := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hn (i : ℕ) (hi : i ≤ N) : (gridNode N i : ℝ) = (i : ℝ) / N := by
    apply min_eq_left
    exact (div_le_one hp).mpr (by exact_mod_cast hi)
  change |(gridNode N k : ℝ) - t| ≤ 1 / N ∧ |(gridNode N (k+1) : ℝ) - t| ≤ 1 / N
  rw [hn k hk.le, hn (k+1) (by omega), Nat.cast_add, Nat.cast_one]
  have aux (i : ℝ) (hi : (k : ℝ) ≤ i) (hi' : i ≤ (k : ℝ)+1) :
      |i / N - (t : ℝ)| ≤ 1 / N := by
    rw [show i / (N : ℝ) - (t : ℝ) = (i - N * (t : ℝ)) / N by
      field_simp, abs_div, abs_of_pos hp, div_le_div_iff_of_pos_right hp, abs_le]
    constructor <;> linarith
  exact ⟨aux _ le_rfl (by linarith), by
    simpa only [Nat.cast_add, Nat.cast_one] using
      aux ((k : ℝ)+1) (by linarith) le_rfl⟩
noncomputable def interpolant (γ : Bellman.SO2.Curve) (N : ℕ) : unitInterval → ℂ :=
  polygon (fun i => γ (gridNode N i)) N

theorem continuous_interpolant (γ : Bellman.SO2.Curve) (N : ℕ) :
    Continuous (interpolant γ N) := continuous_polygon _ _

theorem interpolant_near (γ : Bellman.SO2.Curve) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t, dist (interpolant γ N t) (γ t) ≤ ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨N₀, ?_⟩
  intro N hN t
  have hp : 0 < N := by
    have : (0 : ℝ) < N := (div_pos one_pos hδ).trans_le
      (hN₀.le.trans (by exact_mod_cast hN))
    exact_mod_cast this
  have hs : (1 : ℝ) / N < δ := (div_lt_iff₀ (by exact_mod_cast hp)).mpr (by
    have : (1 : ℝ) / δ < N := hN₀.trans_le (by exact_mod_cast hN)
    have := (div_lt_iff₀ hδ).mp this
    nlinarith)
  obtain ⟨k, hk, h0, h1⟩ := cell_exists hp t
  obtain ⟨ha, hb⟩ := node_near hp hk t h0 h1
  exact polygon_cell_near _ hk t h0 h1
    ((hd (ha.trans_lt hs)).le) ((hd (hb.trans_lt hs)).le)

theorem polygon_node (p : ℕ → ℂ) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (t : unitInterval) (ht : (N : ℝ) * t = k) : polygon p N t = p k := by
  by_cases h : k < N
  · rw [polygon_cell p h t (by rw [ht]) (by rw [ht]; linarith), ht, sub_self,
      zero_smul, add_zero]
  · have he : k = N := by omega
    subst k
    let j := N-1
    have hj : j < N := by dsimp [j]; omega
    have hj' : j+1 = N := by dsimp [j]; omega
    have hjr : (j : ℝ)+1 = N := by exact_mod_cast hj'
    rw [polygon_cell p hj t (by rw [ht]; exact_mod_cast hj.le)
      (by rw [ht, ← hjr]), ht]
    have : (N : ℝ) - j = 1 := by linarith
    rw [this, one_smul, hj']
    abel

theorem interpolant_hausdorff (γ : Bellman.SO2.Curve) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      Metric.hausdorffDist (range (interpolant γ N)) (range γ) ≤ ε ∧
      Metric.hausdorffDist (convexHull ℝ (range (interpolant γ N)))
        (convexHull ℝ (range γ)) ≤ ε := by
  obtain ⟨N₀, h⟩ := interpolant_near γ hε
  refine ⟨N₀, fun N hN => ?_⟩
  have h₁ : ∀ x ∈ range (interpolant γ N), ∃ y ∈ range γ, dist x y ≤ ε := by
    rintro _ ⟨t, rfl⟩
    exact ⟨γ t, ⟨t, rfl⟩, h N hN t⟩
  have h₂ : ∀ x ∈ range γ, ∃ y ∈ range (interpolant γ N), dist x y ≤ ε := by
    rintro _ ⟨t, rfl⟩
    exact ⟨interpolant γ N t, ⟨t, rfl⟩, by rw [dist_comm]; exact h N hN t⟩
  exact ⟨Metric.hausdorffDist_le_of_mem_dist hε.le h₁ h₂,
    hausdorff_hull_le hε.le h₁ h₂⟩

theorem interpolant_node (γ : Bellman.SO2.Curve) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    interpolant γ N (gridNode N k) = γ (gridNode N k) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  apply polygon_node _ hN hk
  change (N : ℝ) * min ((k : ℝ) / N) 1 = k
  rw [min_eq_left ((div_le_one hp).mpr (by exact_mod_cast hk))]
  field_simp

theorem interpolant_mem_hull (γ : Bellman.SO2.Curve) (N : ℕ) (t : unitInterval) :
    interpolant γ N t ∈ convexHull ℝ (range γ) := by
  by_cases hN : N = 0
  · subst N
    have he : interpolant γ 0 t = γ (gridNode 0 0) := by
      simp [interpolant, polygon]
    rw [he]
    exact subset_convexHull ℝ _ ⟨_, rfl⟩
  · have hp : 0 < N := Nat.pos_of_ne_zero hN
    obtain ⟨k, hk, h0, h1⟩ := cell_exists hp t
    rw [show interpolant γ N t = _ from polygon_cell _ hk t h0 h1]
    let c : ℝ := N * (t : ℝ) - k
    have hc : 0 ≤ c := sub_nonneg.mpr h0
    have hc' : c ≤ 1 := by dsimp [c]; linarith
    change γ (gridNode N k) + c • (γ (gridNode N (k+1)) - γ (gridNode N k)) ∈ _
    have he : γ (gridNode N k) + c • (γ (gridNode N (k+1)) - γ (gridNode N k)) =
        (1-c) • γ (gridNode N k) + c • γ (gridNode N (k+1)) := by
      simp only [sub_smul, one_smul, smul_sub]
      abel
    rw [he]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (mem_range_self (gridNode N k)))
      (subset_convexHull ℝ _ (mem_range_self (gridNode N (k+1)))) (sub_nonneg.mpr hc') hc
      (by ring : (1-c) + c = 1)

private theorem ramp_mono (i : ℕ) : Monotone (fun x => ramp x i) :=
  fun _ _ h => min_le_min_left _ (max_le_max_left _ (sub_le_sub_right h _))

private theorem ramp_bounds (x : ℝ) (i : ℕ) : 0 ≤ ramp x i ∧ ramp x i ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

private theorem ramp_partition (u : ℕ → ℝ) (_hu : Monotone u) (j n : ℕ) :
    (∑ i ∈ Finset.range n, (ramp (u (i+1)) j - ramp (u i) j)) ≤ 1 := by
  rw [Finset.sum_range_sub (fun i => ramp (u i) j)]
  linarith [(ramp_bounds (u n) j).2, (ramp_bounds (u 0) j).1]

private theorem polygon_dist_le (p : ℕ → ℂ) (N : ℕ) {s t : unitInterval}
    (hst : s ≤ t) :
    dist (polygon p N t) (polygon p N s) ≤
      ∑ j ∈ Finset.range N, (ramp (N * (t : ℝ)) j - ramp (N * (s : ℝ)) j) *
        ‖p (j+1) - p j‖ := by
  have hm : (N : ℝ) * (s : ℝ) ≤ N * (t : ℝ) :=
    mul_le_mul_of_nonneg_left hst (by positivity)
  rw [dist_eq_norm]
  unfold polygon
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [← sub_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (ramp_mono j hm))]

theorem polygon_length_le (p : ℕ → ℂ) (N : ℕ) :
    Bellman.SO2.length ⟨polygon p N, continuous_polygon p N⟩ ≤
      ENNReal.ofReal (∑ j ∈ Finset.range N, ‖p (j+1) - p j‖) := by
  unfold Bellman.SO2.length eVariationOn
  apply iSup_le
  rintro ⟨n, u, hu, _⟩
  have hd (i : ℕ) := polygon_dist_le p N (hu (show i ≤ i+1 by omega))

  have hs : (∑ i ∈ Finset.range n, dist (polygon p N (u (i+1))) (polygon p N (u i))) ≤
      ∑ j ∈ Finset.range N, ‖p (j+1) - p j‖ := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range N,
          (ramp (N * (u (i+1) : ℝ)) j - ramp (N * (u i : ℝ)) j) * ‖p (j+1) - p j‖ :=
        Finset.sum_le_sum fun i _ => hd i
      _ = ∑ j ∈ Finset.range N, (∑ i ∈ Finset.range n,
          (ramp (N * (u (i+1) : ℝ)) j - ramp (N * (u i : ℝ)) j)) * ‖p (j+1) - p j‖ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        simpa using mul_le_mul_of_nonneg_right
          (ramp_partition (fun i => (N : ℝ) * (u i : ℝ))
            (fun i k hik => mul_le_mul_of_nonneg_left (hu hik) (by positivity)) j n)
          (norm_nonneg (p (j+1) - p j))
  change (∑ i ∈ Finset.range n, edist (polygon p N (u (i+1))) (polygon p N (u i))) ≤ _
  simp only [edist_dist]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => dist_nonneg)]
  exact ENNReal.ofReal_le_ofReal hs

private theorem gridNode_mono (N : ℕ) : Monotone (gridNode N) := by
  intro i j hij
  change min ((i : ℝ) / N) 1 ≤ min ((j : ℝ) / N) 1
  exact min_le_min_right _ (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity))

theorem interpolant_length_le (γ : Bellman.SO2.Curve) (N : ℕ) :
    Bellman.SO2.length ⟨interpolant γ N, continuous_interpolant γ N⟩ ≤
      Bellman.SO2.length γ := by
  have h := Bellman.SO2.partition_le_length γ N (gridNode_mono N)
  have he : ENNReal.ofReal (∑ j ∈ Finset.range N, ‖γ (gridNode N (j+1)) - γ (gridNode N j)‖) =
      ∑ j ∈ Finset.range N, edist (γ (gridNode N (j+1))) (γ (gridNode N j)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => norm_nonneg _)]
    simp only [edist_dist, dist_eq_norm]
  exact (polygon_length_le (fun i => γ (gridNode N i)) N).trans (he.le.trans h)

end Bellman.Analysis















