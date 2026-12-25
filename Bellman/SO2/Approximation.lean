import Bellman.SO2.Polygonal
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.ENNReal.BigOperators

/-!
# From finite polygonal estimates to arbitrary continuous rectifiable curves

An increasing time grid produces an inscribed polygonal chain no longer
than the curve. Its vertices approximate the entire compact range, so the
support error in every unit direction tends uniformly to zero.
-/

open scoped ENNReal
open Set

namespace Bellman.SO2

theorem chainLength_range_map (n : ℕ) (p : ℕ → ℂ) :
    chainLength ((List.range (n + 1)).map p) =
      ∑ i ∈ Finset.range n, ‖p (i + 1) - p i‖ := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hhead : (List.range (n + 2)).map p =
        p 0 :: (List.range (n + 1)).map (fun i => p (i + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    have htail : (List.range (n + 1)).map (fun i => p (i + 1)) =
        p 1 :: (List.range n).map (fun i => p (i + 2)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    rw [hhead, htail, chainLength, ← htail, ih, Finset.sum_range_succ']
    simp only [zero_add]
    rw [add_comm]

theorem sampled_chain_le_length (γ : Curve) (hγ : Rectifiable γ) {t : ℕ → unitInterval}
    (ht : Monotone t) (n : ℕ) :
    chainLength ((List.range (n + 1)).map (fun i => γ (t i))) ≤ (length γ).toReal := by
  rw [chainLength_range_map, ← ENNReal.ofReal_le_iff_le_toReal hγ,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  simpa only [edist_dist, dist_eq_norm] using partition_le_length γ n ht

private noncomputable def grid (N : ℕ) (hN : 0 < N) (i : ℕ) : unitInterval :=
  ⟨((min i N : ℕ) : ℝ) / N, by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hi : ((min i N : ℕ) : ℝ) ≤ N := by exact_mod_cast min_le_right i N
    exact ⟨by positivity, (div_le_iff₀ hN').mpr (by simp only [one_mul]; exact hi)⟩⟩

private theorem grid_monotone (N : ℕ) (hN : 0 < N) : Monotone (grid N hN) := by
  intro i j hij
  change ((min i N : ℕ) : ℝ) / N ≤ ((min j N : ℕ) : ℝ) / N
  exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_min hij (le_refl N)) (by positivity)

theorem exists_polygon_near_curve (γ : Curve) (hγ : Rectifiable γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ xs : List ℂ, xs ≠ [] ∧ chainLength xs ≤ (length γ).toReal ∧
      ∀ p ∈ range γ, ∃ q ∈ xs, dist p q < ε := by
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (isCompact_univ.uniformContinuousOn_of_continuous γ.continuous.continuousOn
      |> uniformContinuousOn_univ.mp) ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN' : 0 < (N : ℝ) := (div_pos one_pos hδ).trans hN
  have hNat : 0 < N := by exact_mod_cast hN'
  have hstep : (1 : ℝ) / N < δ := (div_lt_iff₀ hN').mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp hN)
  let t := grid N hNat
  let xs := (List.range (N + 1)).map fun i => γ (t i)
  have hn : xs ≠ [] := by simp [xs]
  refine ⟨xs, hn, sampled_chain_le_length γ hγ (grid_monotone _ _) N, ?_⟩
  rintro _ ⟨s, rfl⟩
  let i := ⌊(N : ℝ) * (s : ℝ)⌋₊
  have hprod : 0 ≤ (N : ℝ) * (s : ℝ) := mul_nonneg hN'.le s.2.1
  have hprod_le : (N : ℝ) * (s : ℝ) ≤ N := by simpa using mul_le_mul_of_nonneg_left s.2.2 hN'.le
  have hi : i ≤ N := Nat.floor_le_of_le hprod_le
  have hi₀ : (i : ℝ) ≤ (N : ℝ) * (s : ℝ) := Nat.floor_le hprod
  have hi₁ : (N : ℝ) * (s : ℝ) < i + 1 := Nat.lt_floor_add_one _
  have he : ((t i : unitInterval) : ℝ) = (i : ℝ) / N := by
    change ((min i N : ℕ) : ℝ) / N = _
    rw [min_eq_left hi]
  have hdist : dist s (t i) < δ := by
    change dist (s : ℝ) ((t i : unitInterval) : ℝ) < δ
    rw [Real.dist_eq, he, abs_of_nonneg (by
      apply sub_nonneg.mpr
      rw [div_le_iff₀ hN', mul_comm (s : ℝ)]
      exact hi₀)]
    apply lt_trans _ hstep
    apply (lt_div_iff₀ hN').mpr
    have hi' : ((i : ℝ) / N) * N = i := div_mul_cancel₀ _ hN'.ne'
    rw [sub_mul, hi', mul_comm (s : ℝ)]
    linarith only [hi₁]
  exact ⟨γ (t i), List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩, huc hdist⟩

theorem support_le_of_near {K L : Set ℂ} (hK : K.Nonempty) (hL : IsCompact L)
    {ε : ℝ} (hnear : ∀ p ∈ K, ∃ q ∈ L, dist p q ≤ ε) (n : ℂ) :
    support K n ≤ support L n + ‖n‖ * ε := by
  apply support_le hK
  intro p hp
  obtain ⟨q, hq, hd⟩ := hnear p hp
  have hdot : dot n (p - q) ≤ ‖n‖ * ε := (dot_le n _).trans
    (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hd) (norm_nonneg _))
  rw [dot_sub] at hdot
  linarith only [hdot, dot_le_support hL hq n]

private theorem supportCost_le_of_near {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {K L : Set ℂ} (hK : K.Nonempty) (hL : IsCompact L)
    {ε : ℝ} (hnear : ∀ p ∈ K, ∃ q ∈ L, dist p q ≤ ε) {n : ℂ} (hn : ‖n‖ = 1) :
    supportCost a b K n ≤ supportCost a b L n +
      (b * ‖firstNormal a b‖ + a * ‖secondNormal a b‖ + 1) * ε := by
  have h₁ := support_le_of_near hK hL hnear (firstNormal a b * n)
  have h₂ := support_le_of_near hK hL hnear (secondNormal a b * n)
  have h₃ := support_le_of_near hK hL hnear n
  rw [norm_mul, hn, mul_one] at h₁ h₂
  rw [hn, one_mul] at h₃
  unfold supportCost
  linarith only [mul_le_mul_of_nonneg_left h₁ hb, mul_le_mul_of_nonneg_left h₂ ha, h₃]

/-- A finite-chain support estimate suffices for a lower bound on arbitrary rectifiable paths. -/
theorem length_lower_of_finite_support_bound {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a^2 + b^2 = 1) (hρ : 0 < ρ)
    (hfinite : ∀ xs : List ℂ, xs ≠ [] → ∃ n : ℂ, ‖n‖ = 1 ∧
      supportCost a b {p | p ∈ xs} n ≤ ρ * chainLength xs)
    (γ : Curve) (hγ : Rectifiable γ) (he : Escapes a b (range γ)) :
    ENNReal.ofReal (a * b / ρ) ≤ length γ := by
  rw [ENNReal.ofReal_le_iff_le_toReal hγ]
  apply (div_le_iff₀ hρ).mpr
  rw [mul_comm (length γ).toReal ρ]
  by_contra! h
  let C := b * ‖firstNormal a b‖ + a * ‖secondNormal a b‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let ε := (a * b - ρ * (length γ).toReal) / (2 * C)
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  obtain ⟨xs, hxs, hlen, hnear⟩ := exists_polygon_near_curve γ hγ hε
  obtain ⟨n, hn, hbound⟩ := hfinite xs hxs
  have hf : IsCompact {p : ℂ | p ∈ xs} := (List.finite_toSet _).isCompact
  have hnear' : ∀ p ∈ range γ, ∃ q ∈ {q | q ∈ xs}, dist p q ≤ ε := by
    intro p hp
    obtain ⟨q, hq, hd⟩ := hnear p hp
    exact ⟨q, hq, hd.le⟩
  have hap := supportCost_le_of_near ha.le hb.le (range_nonempty γ) hf hnear' hn
  change supportCost a b (range γ) n ≤ supportCost a b {p | p ∈ xs} n + C * ε at hap
  have hthreshold := (escapes_iff_supportCost ha hb hab (isCompact_range γ.continuous)
    (range_nonempty γ)).mp he n hn
  have hmul : C * ε = (a * b - ρ * (length γ).toReal) / 2 := by
    dsimp [ε]
    field_simp [hC.ne']
    ring
  rw [hmul] at hap
  have hc := hbound.trans (mul_le_mul_of_nonneg_left hlen hρ.le)
  have hbad := hthreshold.trans (hap.trans (add_le_add_right hc _))
  linarith only [hbad, h]

end Bellman.SO2
