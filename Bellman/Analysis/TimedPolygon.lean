import Bellman.Analysis.Inscribed

open Set Bellman.SO2
noncomputable section
namespace Bellman.Analysis

variable (γ : Curve) (u : ℕ → unitInterval)

def fraction (i : ℕ) (t : unitInterval) : ℝ :=
  min 1 (max 0 (((t : ℝ) - u i) / ((u (i+1) : ℝ) - u i)))

theorem fraction_bounds (i : ℕ) (t : unitInterval) :
    fraction u i t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem fraction_mono (hu : Monotone u) (i : ℕ) : Monotone (fraction u i) := by
  intro s t h
  have hi : (u i : ℝ) ≤ u (i+1) := hu (Nat.le_succ i)
  exact min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub (show (s:ℝ) ≤ t from h) le_rfl) (sub_nonneg.mpr hi)))

def timed (N : ℕ) (t : unitInterval) :=
  γ (u 0) + ∑ i ∈ Finset.range N, fraction u i t • (γ (u (i+1)) - γ (u i))

theorem timed_continuous (N : ℕ) : Continuous (timed γ u N) := by
  unfold timed fraction
  fun_prop

theorem timed_partial (hu : Monotone u) {k N : ℕ} (hk : k ≤ N) (t : unitInterval)
    (ht : t ≤ u k) : timed γ u N t = timed γ u k t := by
  unfold timed
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono hk)
  intro i _ h
  have le : (t : ℝ) ≤ u i := ht.trans (hu (le_of_not_gt (fun hi => h (Finset.mem_range.mpr hi))))
  have pos : (u i : ℝ) ≤ u (i+1) := hu (Nat.le_succ i)
  have zero : fraction u i t = 0 := by
    unfold fraction
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le)
      (sub_nonneg.mpr pos)),min_eq_right zero_le_one]
  rw [zero,zero_smul]

theorem timed_finished (hu : Monotone u) (k : ℕ) (t : unitInterval) (ht : u k ≤ t) :
    timed γ u k t = γ (u k) := by
  unfold timed
  have e : (∑ i ∈ Finset.range k, fraction u i t • (γ (u (i+1)) - γ (u i))) =
      ∑ i ∈ Finset.range k, (γ (u (i+1)) - γ (u i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rcases (hu (Nat.le_succ i)).eq_or_lt with h|h
    · rw [h,sub_self,smul_zero]
    have pos : (u i : ℝ) < u (i+1) := h
    have top : (u (i+1) : ℝ) ≤ t := (hu (Finset.mem_range.mp hi)).trans ht
    have one : fraction u i t = 1 := min_eq_left (le_max_of_le_right
      ((one_le_div (sub_pos.mpr pos)).mpr (by linarith)))
    rw [one,one_smul]
  rw [e,Finset.sum_range_sub (fun i => γ (u i))]
  abel

theorem timed_node (hu : Monotone u) {k N : ℕ} (hk : k ≤ N) :
    timed γ u N (u k) = γ (u k) := by
  rw [timed_partial γ u hu hk _ le_rfl,timed_finished γ u hu k _ le_rfl]

theorem timed_cell (hu : Monotone u) {k N : ℕ} (hk : k < N) (t : unitInterval)
    (ht : t ∈ Icc (u k) (u (k+1))) :
    timed γ u N t = (1-fraction u k t) • γ (u k) + fraction u k t • γ (u (k+1)) := by
  rw [timed_partial γ u hu (Nat.succ_le_of_lt hk) t ht.2]
  have step : timed γ u (k+1) t = timed γ u k t +
      fraction u k t • (γ (u (k+1)) - γ (u k)) := by
    simp only [timed,Finset.sum_range_succ,add_assoc]
  rw [step,timed_finished γ u hu _ t ht.1,sub_smul,one_smul,smul_sub]
  abel

theorem timed_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ (v : ℕ → unitInterval) (N : ℕ), Monotone v → v 0 = 0 → v N = 1 →
      (∀ i < N, dist (v i) (v (i+1)) ≤ δ) → ∀ t, dist (timed γ v N t) (γ t) ≤ ε := by
  obtain ⟨d,hd,hc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) ε hε
  refine ⟨d/2,by positivity,?_⟩
  intro v N hv h0 hN mesh t
  have cell (n : ℕ) (ht : t ≤ v n) : t = v 0 ∨ ∃ i < n, t ∈ Icc (v i) (v (i+1)) := by
    induction n with
    | zero => exact Or.inl (ht.antisymm (by rw [h0]; exact t.property.1))
    | succ n ih =>
      rcases le_total t (v n) with h|h
      · rcases ih h with a|⟨i,hi,b⟩
        · exact Or.inl a
        · exact Or.inr ⟨i,by omega,b⟩
      · exact Or.inr ⟨n,by omega,h,ht⟩
  rcases cell N (by rw [hN]; exact t.property.2) with rfl|⟨i,hi,ht⟩
  · rw [timed_node γ v hv (Nat.zero_le N),dist_self]
    exact hε.le
  have lo : (v i : ℝ) ≤ t := ht.1
  have up : (t : ℝ) ≤ v (i+1) := ht.2
  have bound := mesh i hi
  change |(v i : ℝ) - v (i+1)| ≤ d/2 at bound
  have l : dist (v i) t < d := by
    change |(v i : ℝ) - t| < d
    rw [abs_lt]; constructor <;> linarith [(abs_le.mp bound).1]
  have r : dist (v (i+1)) t < d := by
    change |(v (i+1) : ℝ) - t| < d
    rw [abs_lt]; constructor <;> linarith [(abs_le.mp bound).1]
  rw [timed_cell γ v hv hi t ht]
  have b := fraction_bounds v i t
  exact (convex_closedBall (γ t) ε (Metric.mem_closedBall.mpr (hc l).le)
    (Metric.mem_closedBall.mpr (hc r).le) (sub_nonneg.mpr b.2) b.1
    (by ring : (1-fraction v i t)+fraction v i t=1) : _ ∈ Metric.closedBall (γ t) ε)

theorem timed_length (hu : Monotone u) (N : ℕ) :
    length ⟨timed γ u N,timed_continuous γ u N⟩ =
      ∑ i ∈ Finset.range N, edist (γ (u (i+1))) (γ (u i)) := by
  let p := fun i => γ (u i)
  apply le_antisymm
  · unfold length eVariationOn
    apply iSup_le
    rintro ⟨n, w, hw, _⟩
    have hd (i : ℕ) : dist (timed γ u N (w (i+1))) (timed γ u N (w i)) ≤
        ∑ j ∈ Finset.range N, (fraction u j (w (i+1)) - fraction u j (w i)) *
          ‖p (j+1) - p j‖ := by
      rw [dist_eq_norm]
      unfold timed
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [← sub_smul,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (fraction_mono u hu j (hw (Nat.le_succ i))))]
    change (∑ i ∈ Finset.range n, edist (timed γ u N (w (i+1))) (timed γ u N (w i))) ≤ _
    simp only [edist_dist]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => dist_nonneg),
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => dist_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    apply (Finset.sum_le_sum (s := Finset.range n) (fun i _ => hd i)).trans
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Finset.sum_mul, Finset.sum_range_sub (fun k => fraction u j (w k)),dist_eq_norm]
    have h : fraction u j (w n) - fraction u j (w 0) ≤ 1 := by
      linarith [(fraction_bounds u j (w n)).2,(fraction_bounds u j (w 0)).1]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  · apply le_trans _ (partition_le_length _ N hu)
    apply Finset.sum_le_sum
    intro i hi
    have h := Finset.mem_range.mp hi
    change _ ≤ edist (timed γ u N (u (i+1))) (timed γ u N (u i))
    rw [timed_node γ u hu h,timed_node γ u hu h.le]

theorem timed_length_le (hu : Monotone u) (N : ℕ) :
    length ⟨timed γ u N,timed_continuous γ u N⟩ ≤ length γ := by
  rw [timed_length γ u hu]
  exact partition_le_length γ N hu

end Bellman.Analysis
