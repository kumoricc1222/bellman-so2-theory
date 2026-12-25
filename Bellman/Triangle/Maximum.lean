import Bellman.Triangle.Lower
import Bellman.Analysis.Compact

open Set Bellman.SO2 Bellman.Analysis
noncomputable section
namespace Bellman.General.Forest
variable (T : Forest)

def D := sSup ((fun γ : Curve => T.m (range γ)) '' normalized)

theorem maximum : ∃ γ ∈ normalized, T.m (range γ) = T.D ∧
    ∀ η ∈ normalized, T.m (range η) ≤ T.D := by
  have e : normalized.Nonempty := ⟨_,normalized_zero⟩
  obtain ⟨_,hg⟩ := (compact_normalized.image T.continuous_score).exists_isGreatest (e.image _)
  obtain ⟨γ,hγ,rfl⟩ := hg.1
  exact ⟨γ,hγ,hg.csSup_eq.symm,fun η hη => by
    unfold D; rw [hg.csSup_eq]; exact hg.2 (mem_image_of_mem _ hη)⟩

def discrepancy (U : Forest) := (‖T.u-U.u‖+‖T.v-U.v‖+‖T.w-U.w‖)/2

theorem compare_score (U : Forest) {γ : Curve} (hg : γ ∈ normalized) :
    T.m (range γ) - U.m (range γ) ≤ T.discrepancy U := by
  have h := isCompact_range γ.continuous
  have e : (range γ).Nonempty := range_nonempty _
  obtain ⟨q,hq,eq,_⟩ := U.minimum h e
  have b : ∀ p ∈ range γ, ‖p‖ ≤ 1/2 := by
    rintro _ ⟨t,rfl⟩
    exact normalized_bounded hg t
  have d (x y : ℂ) := support_diff h e b (q*x) (q*y)
  simp only [← mul_sub,norm_mul,hq,one_mul] at d
  have a := (T.le_m h e _).mp le_rfl q hq
  unfold phi at eq a
  unfold discrepancy
  linarith only [eq,a,d T.u U.u,d T.v U.v,d T.w U.w]

theorem stability (U : Forest) : |T.D - U.D| ≤ T.discrepancy U := by
  have aux (S V : Forest) : S.D - V.D ≤ S.discrepancy V := by
    obtain ⟨γ,hγ,eq,_⟩ := S.maximum
    obtain ⟨_,_,_,b⟩ := V.maximum
    linarith [S.compare_score V hγ,b γ hγ]
  exact abs_sub_le_iff.mpr ⟨aux T U, by
    simpa only [discrepancy,norm_sub_rev U.u T.u,norm_sub_rev U.v T.v,norm_sub_rev U.w T.w]
      using aux U T⟩

theorem continuous_D {P : Type*} [TopologicalSpace P] (F : P → Forest)
    (a : Continuous (fun p => (F p).A)) (b : Continuous (fun p => (F p).B))
    (c : Continuous (fun p => (F p).C)) : Continuous (fun p => (F p).D) := by
  rw [continuous_iff_continuousAt]
  intro p
  have cont : Continuous (fun x => (F x).discrepancy (F p)) := by
    have j (x : ℂ) : J x = Complex.I*x := by apply Complex.ext <;> simp [J]
    simp only [discrepancy,w,u,v,j]
    fun_prop
  have zero : (F p).discrepancy (F p) = 0 := by simp [discrepancy]
  have h := cont.tendsto p
  simp only [zero] at h
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun x => by
    rw [Real.dist_eq]; exact (F x).stability (F p)) h

open Filter Topology

theorem limit_maximizer (F : ℕ → Forest) (γ : ℕ → Curve)
    (hf : Tendsto (fun n => (F n).discrepancy T) atTop (𝓝 0))
    (hn : ∀ n, γ n ∈ normalized)
    (he : ∀ n, (F n).m (range (γ n)) = (F n).D) :
    ∃ η ∈ normalized, T.m (range η) = T.D ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (γ ∘ φ) atTop (𝓝 η) := by
  obtain ⟨η,hη,φ,hφ,lim⟩ := compact_normalized.tendsto_subseq hn
  refine ⟨η,hη,?_,φ,hφ,lim⟩
  have a := T.continuous_score.continuousAt.tendsto.comp lim
  have b := hf.comp hφ.tendsto_atTop
  have d := (a.add (b.add b))
  simp only [add_zero] at d
  apply le_antisymm
  · obtain ⟨_,_,_,h⟩ := T.maximum
    exact h η hη
  · apply ge_of_tendsto d
    filter_upwards [] with i
    have h := (F (φ i)).compare_score T (hn (φ i))
    rw [he] at h
    have l := (abs_le.mp ((F (φ i)).stability T)).1
    simp only [Function.comp_apply]
    linarith

end Bellman.General.Forest
