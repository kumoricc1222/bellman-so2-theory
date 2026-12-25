import Bellman.Triangle.Sagitta

open Set
noncomputable section
namespace Bellman.Calibration

/-- Vertices of the envelope of the independently split atoms at a cut. -/
def corners {ι : Type*} (p : ℂ) (v : ι → ℂ) (s : Finset ι) : Set ℂ :=
  {x | ∃ a : Finset ι, a ⊆ s ∧ x = p + ∑ i ∈ a, v i}

theorem finite_corners {ι : Type*} (p : ℂ) (v : ι → ℂ) (s : Finset ι) :
    (corners p v s).Finite := by
  apply ((s.powerset.finite_toSet).image (fun a => p + ∑ i ∈ a, v i)).subset
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,Finset.mem_powerset.mpr ha,rfl⟩

/-- Independent atom fractions fill a zonotope. A single diagonal between
the first and last corners would miss the other subset sums. -/
theorem independent_hull {ι : Type*} (s : Finset ι) (v : ι → ℂ) (p : ℂ)
    (r : ι → ℝ) (h : ∀ i ∈ s, r i ∈ Icc (0:ℝ) 1) :
    p + ∑ i ∈ s, r i • v i ∈ convexHull ℝ (corners p v s) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    apply subset_convexHull
    exact ⟨∅,by simp,by simp⟩
  | @insert i s hi ih =>
    have hs := fun j (hj : j ∈ s) => h j (Finset.mem_insert_of_mem hj)
    have lo : corners p v s ⊆ corners p v (insert i s) := by
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨a,ha.trans (Finset.subset_insert _ _),rfl⟩
    have up : corners (p+v i) v s ⊆ corners p v (insert i s) := by
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨insert i a,Finset.insert_subset_insert i ha,by
        rw [Finset.sum_insert (show i ∉ a from fun z => hi (ha z)),add_assoc]⟩
    have m := h i (Finset.mem_insert_self _ _)
    have e := (convex_convexHull ℝ _)
      (convexHull_mono lo (ih p hs)) (convexHull_mono up (ih (p+v i) hs))
      (sub_nonneg.mpr m.2) m.1 (sub_add_cancel 1 (r i))
    rw [Finset.sum_insert hi]
    convert e using 1
    module

theorem independent_pair_bound {ι κ : Type*} {s : Finset ι} {t : Finset κ}
    (p q : ℂ) (v : ι → ℂ) (w : κ → ℂ) (r : ι → ℝ) (u : κ → ℝ) {R : ℝ}
    (hr : ∀ i ∈ s, r i ∈ Icc (0:ℝ) 1) (hu : ∀ j ∈ t, u j ∈ Icc (0:ℝ) 1)
    (bound : ∀ a : Finset ι, a ⊆ s → ∀ b : Finset κ, b ⊆ t →
      ‖(q + ∑ j ∈ b, w j) - (p + ∑ i ∈ a, v i)‖ ≤ R) :
    ‖(q + ∑ j ∈ t, u j • w j) - (p + ∑ i ∈ s, r i • v i)‖ ≤ R := by
  rw [← dist_eq_norm]
  refine Bellman.General.hull_distance ?_ _ (independent_hull s v p r hr)
    _ (independent_hull t w q u hu)
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  rw [dist_eq_norm]
  exact bound a ha b hb

end Bellman.Calibration
