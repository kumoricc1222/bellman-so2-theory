import Bellman.Analysis.Polygon
import Bellman.Triangle.Lower

open Set Filter Topology Bellman.SO2 Bellman.General
noncomputable section
namespace Bellman.Analysis

/-- Ordered samples of a curve, including both endpoints of the partition. -/
def inscribed (γ : Curve) (u : ℕ → unitInterval) (n : ℕ) : List ℂ :=
  (List.range (n+1)).map (fun i => γ (u i))

theorem mem_inscribed {γ : Curve} {u : ℕ → unitInterval} {n : ℕ} {p : ℂ} :
    p ∈ inscribed γ u n ↔ ∃ i ≤ n, γ (u i) = p := by
  simp [inscribed, List.mem_map, List.mem_range, Nat.lt_succ_iff]

theorem inscribed_length_le (γ : Curve) (hγ : Rectifiable γ)
    (u : ℕ → unitInterval) (n : ℕ) (hu : Monotone u) :
    chainLength (inscribed γ u n) ≤ (length γ).toReal :=
  sampled_chain_le_length γ hγ hu n

/-- A bound on successive parameter gaps makes the samples a net.
Only the first n steps matter, and repeated partition points are allowed. -/
theorem partition_net (u : ℕ → unitInterval) (n : ℕ) {δ : ℝ}
    (hu : ∀ i < n, dist (u i) (u (i+1)) ≤ δ)
    (hδ : 0 ≤ δ) (t : unitInterval) (h0 : u 0 ≤ t) (hn : t ≤ u n) :
    ∃ i ≤ n, dist t (u i) ≤ δ := by
  induction n with
  | zero =>
    have he : t = u 0 := le_antisymm hn h0
    subst t
    exact ⟨0, le_rfl, by simpa using hδ⟩
  | succ n ih =>
    by_cases h : t ≤ u n
    · obtain ⟨i,hi,hd⟩ := ih (fun i hi => hu i (by omega)) h
      exact ⟨i,by omega,hd⟩
    · refine ⟨n+1,le_rfl,?_⟩
      have a : (u n : ℝ) ≤ t := le_of_lt (lt_of_not_ge h)
      have b : (t : ℝ) ≤ u (n+1) := hn
      have d := hu n (by omega)
      change |(u n : ℝ) - (u (n+1) : ℝ)| ≤ δ at d
      change |(t : ℝ) - (u (n+1) : ℝ)| ≤ δ
      rw [abs_of_nonpos (sub_nonpos.mpr b)]
      rw [abs_of_nonpos (by linarith : (u n : ℝ) - u (n+1) ≤ 0)] at d
      linarith

/-- Uniform approximation on any sufficiently fine partition, with no
assumption of equal mesh widths. The support estimate holds for all vectors. -/
theorem inscribed_approx (γ : Curve) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (u : ℕ → unitInterval) (n : ℕ), u 0 = 0 → u n = 1 →
      (∀ i < n, dist (u i) (u (i+1)) ≤ δ) →
      Metric.hausdorffDist (nodes (inscribed γ u n)) (range γ) ≤ ε ∧
      Metric.hausdorffDist (convexHull ℝ (nodes (inscribed γ u n)))
        (convexHull ℝ (range γ)) ≤ ε ∧
      ∀ q : ℂ, |support (nodes (inscribed γ u n)) q - support (range γ) q| ≤ ‖q‖ * ε := by
  obtain ⟨d,hd,hc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) ε hε
  refine ⟨d/2,by positivity,?_⟩
  intro u n h0 hn hu
  have hsub : nodes (inscribed γ u n) ⊆ range γ := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_inscribed.mp hp
    exact mem_range_self _
  have hnear : ∀ p ∈ range γ, ∃ q ∈ nodes (inscribed γ u n), dist p q ≤ ε := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨i,hi,ht⟩ := partition_net u n hu (by positivity) t
      (by rw [h0]; exact t.property.1) (by rw [hn]; exact t.property.2)
    exact ⟨γ (u i),mem_inscribed.mpr ⟨i,hi,rfl⟩,
      (hc (ht.trans_lt (by linarith))).le⟩
  have hrev : ∀ p ∈ nodes (inscribed γ u n), ∃ q ∈ range γ, dist p q ≤ ε := by
    intro p hp
    exact ⟨p,hsub hp,by simpa using hε.le⟩
  refine ⟨Metric.hausdorffDist_le_of_mem_dist hε.le hrev hnear,
    hausdorff_hull_le hε.le hrev hnear,?_⟩
  intro q
  have e : (nodes (inscribed γ u n)).Nonempty :=
    ⟨γ (u 0),mem_inscribed.mpr ⟨0,Nat.zero_le _,rfl⟩⟩
  have a := support_le_of_near e (isCompact_range γ.continuous) hrev q
  have b := support_le_of_near (range_nonempty γ) (compact_nodes _) hnear q
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

/-- The support minimum of the sampled hulls converges for every sequence of
partitions of vanishing mesh. Repeated points and nonuniform grids are allowed. -/
theorem inscribed_score_tendsto (T : Forest) (γ : Curve)
    (u : ℕ → ℕ → unitInterval) (n : ℕ → ℕ)
    (h0 : ∀ m, u m 0 = 0) (h1 : ∀ m, u m (n m) = 1)
    (hm : ∀ ε > (0 : ℝ), ∃ M, ∀ m ≥ M, ∀ i < n m,
      dist (u m i) (u m (i+1)) ≤ ε) :
    Tendsto (fun m => T.m (nodes (inscribed γ (u m) (n m)))) atTop
      (𝓝 (T.m (range γ))) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let η := ε / (2 * (T.perimeter + 1))
  have hη : 0 < η := div_pos hε (by have := T.per_nonneg; positivity)
  obtain ⟨d,hd,hc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) η hη
  obtain ⟨M,hM⟩ := hm (d/2) (by positivity)
  refine ⟨M, fun m hmm => ?_⟩
  let S := nodes (inscribed γ (u m) (n m))
  have hs : S ⊆ range γ := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_inscribed.mp hp
    exact mem_range_self _
  have he : S.Nonempty := ⟨γ (u m 0),mem_inscribed.mpr ⟨0,Nat.zero_le _,rfl⟩⟩
  have ha : ∀ p ∈ range γ, ∃ q ∈ S, dist p q ≤ η := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨i,hi,ht⟩ := partition_net (u m) (n m) (hM m hmm) (by positivity) t
      (by rw [h0]; exact t.property.1) (by rw [h1]; exact t.property.2)
    exact ⟨γ (u m i),mem_inscribed.mpr ⟨i,hi,rfl⟩,(hc (ht.trans_lt (by linarith))).le⟩
  have hb : ∀ p ∈ S, ∃ q ∈ range γ, dist p q ≤ η := by
    intro p hp
    exact ⟨p,hs hp,by simpa using hη.le⟩
  have a := T.near (compact_nodes _) he (isCompact_range γ.continuous) (range_nonempty _) hb
  have b := T.near (isCompact_range γ.continuous) (range_nonempty _) (compact_nodes _) he ha
  have c : T.perimeter * η < ε := by
    dsimp [η]
    have hp := T.per_nonneg
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 2*(T.perimeter+1))).mpr
    nlinarith
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end Bellman.Analysis



