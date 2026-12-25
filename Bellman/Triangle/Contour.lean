import Bellman.Triangle.Chord
import Bellman.Triangle.Certified

open Set Bellman.SO2 Bellman.Calibration MeasureTheory
noncomputable section
namespace Bellman.General

private theorem list_sum {α : Type*} [DecidableEq α] (l : List α) (h : l.Nodup) (f : α → ℂ) :
    (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨a₁,a₂⟩ := List.nodup_cons.mp h
    simp [Finset.sum_insert,a₁,ih a₂]

/-- A bound on all contour chords in a cycle cut after the first vertex
controls actual prefixes even when the measure has a continuous part. -/
theorem prefix_of_chords {n : ℕ} (μ : Measure ℂ)
    (F : Fin (n+1) → ℂ → ℂ) {cycle order : List (Fin (n+1))}
    (hc : CyclicEndRemoval cycle order)
    (nd : order.Nodup) (all : ∀ i, i ∈ order)
    (ht : order.Pairwise (fun a b => a.val ≤ b.val))
    (balanced : (∑ i, ∫ q, F i q ∂μ) = 0)
    (bound : ∀ left right a pre block post, cycle = left ++ a :: right →
      right ++ left = pre ++ block ++ post → ‖G μ F (pre++block) - G μ F pre‖ ≤ 1) :
    ∀ k < n, ‖∑ i ∈ (Finset.univ : Finset (Fin (n+1))).filter
      (fun i => i.val ≤ k), ∫ q, F i q ∂μ‖ ≤ 1 := by
  intro k _
  let f := fun i => ∫ q, F i q ∂μ
  let s := (Finset.univ : Finset (Fin (n+1))).filter (fun i => i.val ≤ k)
  have first : ∃ i ∈ order, i.val ≤ k := ⟨0,all _,Nat.zero_le _⟩
  obtain ⟨l,r,a,p,b,d,e,h,w⟩ := Contour.chronological_force_chord hc
    (fun i => i.val) ht f first
  have v := bound l r a p b d e h
  unfold G at v
  rw [← w,list_sum _ (nd.filter _) f] at v
  have eq : (order.filter (fun i => decide (k < i.val))).toFinset = Finset.univ \ s := by
    ext i
    simp [all,s]
  rw [eq,sum_complement_eq_neg f balanced,norm_neg] at v
  exact v

theorem integral_balance {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (F : ι → Ω → ℂ) (hi : ∀ i, Integrable (F i) μ) (hb : ∀ q, ∑ i, F i q = 0) :
    (∑ i, ∫ q, F i q ∂μ) = 0 := by
  rw [← integral_finset_sum _ (fun i _ => hi i)]
  simp [hb]

namespace Forest
variable (T : Forest)
theorem contour_certificate {n : ℕ} (x : ℕ → ℂ) (M : ℝ)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hm : M ≤ μ.real univ) (hu : ∀ᵐ q ∂μ, ‖q‖ = 1)
    (a : ℂ → Fin 3 → Fin (n+1) → ℝ) (ha : ∀ j i, Measurable (fun q => a q j i))
    (hn : ∀ q j i, 0 ≤ a q j i) (hs : ∀ q j, ∑ i, a q j i = 1)
    (hp : ∀ q j i, a q j i ≠ 0 → dot (T.source q j) (x i.val) =
      support (nodes ((List.range (n+1)).map x)) (T.source q j))
    {cycle order : List (Fin (n+1))} (hc : CyclicEndRemoval cycle order)
    (nd : order.Nodup) (all : ∀ i, i ∈ order) (ht : order.Pairwise (fun a b => a.val ≤ b.val))
    (bound : ∀ left right z pre block post, cycle = left ++ z :: right →
      right ++ left = pre ++ block ++ post →
      let F := fun i q => assigned (T.source q) (a q) i
      ‖G μ F (pre++block) - G μ F pre‖ ≤ 1) :
    T.Certified M ((List.range (n+1)).map x) := by
  refine ⟨n,x,rfl,μ,inferInstance,hm,hu,a,ha,hn,hs,hp,?_⟩
  let F := fun i q => assigned (T.source q) (a q) i
  apply prefix_of_chords μ F hc nd all ht _ bound
  apply integral_balance
  · have ha1 (q : ℂ) (j : Fin 3) (i : Fin (n+1)) : a q j i ≤ 1 := by
      rw [← hs q j]
      exact Finset.single_le_sum (fun k _ => hn q j k) (Finset.mem_univ i)
    apply assigned_integrable T.source a _ ha hn ha1
    intro j
    have g (w : ℂ) : Integrable (fun q : ℂ => q*w) μ := by
      apply Integrable.mono' (integrable_const ‖w‖) (by fun_prop)
      filter_upwards [hu] with q hq
      simp [norm_mul,hq]
    fin_cases j
    exact g T.u
    exact g T.v
    exact g T.w
  · intro q
    exact assigned_balance _ _ (hs q) (T.sum_source q)
end Forest
end Bellman.General
