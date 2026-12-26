import Bellman.RightPilot.Middle
import Bellman.RightPilot.SmallCore
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Bellman.SO2 Bellman.SO2.S26
namespace Bellman.RightPilot

/-- The four remaining squared norms, after removing zero-force labels. -/
def Decreasing (z : ℝ) : Prop :=
  ∀ σ ∈ Icc (0:ℝ) (1/100), ∀ m ∈ ([31,255,1536,1792] : List ℕ),
    ∃ q, HasDerivAt (fun t => ‖aePrefixForce z t 1 (small z t) m‖ ^ 2) q σ ∧ q < 0

theorem four_initial {z : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent) :
    ∀ m ∈ ([31,255,1536,1792] : List ℕ), ‖aePrefixForce z 0 1 (small z 0) m‖^2 ≤ 1 := by
  have hu : z < 3/4 := by linarith only [b,zEvent_mem_slab.2]
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (small_norm_31 hz hu).le
  · exact (small_norm_255 hz hu).le
  · exact pow_le_one₀ (norm_nonneg _) (small_norm_1536 a b)
  · exact (small_norm_1792 hz hu).le

theorem small_of_decreasing {z σ : ℝ} (a : 6/25 ≤ z) (b : z ≤ zEvent)
    (hs : σ ∈ Icc (0:ℝ) (1/100)) (h : Decreasing z) :
    ValidWeights z σ (small z σ) := by
  have four (m : ℕ) (hm : m ∈ ([31,255,1536,1792] : List ℕ)) :
      ‖aePrefixForce z σ 1 (small z σ) m‖ ≤ 1 := by
    let f (t : ℝ) := ‖aePrefixForce z t 1 (small z t) m‖ ^ 2
    have hd : AntitoneOn f (Icc (0:ℝ) (1/100)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro t ht
        obtain ⟨q,hq,_⟩ := h t ht m hm
        exact hq.continuousAt.continuousWithinAt
      · intro t ht
        obtain ⟨q,hq,_⟩ := h t (interior_subset ht) m hm
        exact hq.differentiableAt.differentiableWithinAt
      · intro t ht
        obtain ⟨q,hq,hlt⟩ := h t (interior_subset ht) m hm
        exact hq.deriv.le.trans hlt.le
    have hle := (hd (left_mem_Icc.mpr (by norm_num)) hs hs.1).trans (four_initial a b m hm)
    dsimp only [f] at hle
    nlinarith only [hle]
  apply small_of_critical a b hs
  obtain ⟨e₁,e₂,e₃,e₄⟩ := small_mask_1792 z σ 1 (small z σ)
  intro m hm
  simp only [critical,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact four _ (by decide)
  · exact four _ (by decide)
  · exact four _ (by decide)
  · exact four _ (by decide)
  · rw [e₃]; exact four _ (by decide)
  · rw [e₁]; exact four _ (by decide)
  · rw [e₄]; exact four _ (by decide)
  · rw [e₂]; exact four _ (by decide)

end Bellman.RightPilot
