import Bellman.SO2.Model
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity

open Set
namespace Bellman.Analysis
open Bellman.SO2

def normalized : Set Curve :=
  {γ | γ (⟨1/2, by constructor <;> norm_num⟩ : unitInterval) = 0 ∧ LipschitzWith 1 γ}

theorem normalized_zero : (ContinuousMap.const unitInterval (0 : ℂ)) ∈ normalized := by
  refine ⟨rfl, ?_⟩
  exact (LipschitzWith.const (0 : ℂ)).weaken (by norm_num)

theorem normalized_bounded {γ : Curve} (h : γ ∈ normalized) (t : unitInterval) :
    ‖γ t‖ ≤ 1/2 := by
  have ht := h.2.dist_le_mul t (⟨1/2, by constructor <;> norm_num⟩ : unitInterval)
  rw [h.1, dist_zero_right] at ht
  simp only [NNReal.coe_one, one_mul] at ht
  have hd : dist t (⟨1/2, by constructor <;> norm_num⟩ : unitInterval) ≤ 1/2 := by
    change |(t : ℝ) - 1/2| ≤ 1/2
    rw [abs_le]
    constructor <;> linarith [t.property.1, t.property.2]
  exact ht.trans hd

private noncomputable def mid : unitInterval := ⟨1/2, by constructor <;> norm_num⟩

private def pointwise : Set (unitInterval → ℂ) :=
  {f | f mid = 0 ∧ ∀ x y, dist (f x) (f y) ≤ dist x y}

private theorem closed_pointwise : IsClosed pointwise := by
  have h1 : IsClosed {f : unitInterval → ℂ | f mid = 0} :=
    isClosed_eq (continuous_apply _) continuous_const
  have h2 : IsClosed {f : unitInterval → ℂ | ∀ x y, dist (f x) (f y) ≤ dist x y} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const
  exact h1.inter h2

private theorem image_normalized :
    ContinuousMap.toFun '' normalized = pointwise := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨hg.1, ?_⟩
    intro x y
    simpa using hg.2.dist_le_mul x y
  · intro hf
    have hl : LipschitzWith 1 f :=
      LipschitzWith.of_dist_le_mul (by simpa using hf.2)
    exact ⟨⟨f, hl.continuous⟩, ⟨hf.1, hl⟩, rfl⟩

private theorem compact_pointwise : IsCompact pointwise := by
  apply (isCompact_pi_infinite (fun _ : unitInterval =>
    isCompact_closedBall (0 : ℂ) (1/2 : ℝ))).of_isClosed_subset closed_pointwise
  intro f hf t
  have hl : LipschitzWith 1 f :=
    LipschitzWith.of_dist_le_mul (by simpa using hf.2)
  have ht := normalized_bounded (γ := ⟨f, hl.continuous⟩) ⟨hf.1, hl⟩ t
  simpa [Metric.mem_closedBall, dist_zero_right] using ht

private theorem equicont_normalized :
    Equicontinuous (fun g : normalized => (g.val : unitInterval → ℂ)) := by
  intro x
  rw [Metric.equicontinuousAt_iff_pair]
  intro ε hε
  refine ⟨Metric.ball x (ε / 2), Metric.ball_mem_nhds _ (by positivity), ?_⟩
  intro y hy z hz g
  have h := g.property.2.dist_le_mul y z
  simp only [NNReal.coe_one, one_mul] at h
  have hy' : dist y x < ε / 2 := Metric.mem_ball.mp hy
  have hz' : dist z x < ε / 2 := Metric.mem_ball.mp hz
  rw [dist_comm z x] at hz'
  exact lt_of_le_of_lt h (lt_of_le_of_lt (dist_triangle y x z) (by linarith))

theorem compact_normalized : IsCompact normalized :=
  ArzelaAscoli.isCompact_of_equicontinuous normalized
    (image_normalized ▸ compact_pointwise) equicont_normalized
theorem normalized_length {γ : Curve} (h : γ ∈ normalized) : length γ ≤ 1 := by
  have hv : eVariationOn (fun x : unitInterval => (x : ℝ)) univ ≤ 1 := by
    have hm : MonotoneOn (fun x : unitInterval => (x : ℝ)) univ :=
      fun _ _ _ _ hxy => hxy
    have hi : (univ : Set unitInterval) ∩ Icc ⟨0, by constructor <;> norm_num⟩
        ⟨1, by constructor <;> norm_num⟩ = univ := by
      ext x
      simp only [mem_inter_iff, mem_univ, true_and, mem_Icc, iff_true]
      exact ⟨x.property.1, x.property.2⟩
    have hb := hm.eVariationOn_le
      (a := (⟨0, by constructor <;> norm_num⟩ : unitInterval))
      (b := (⟨1, by constructor <;> norm_num⟩ : unitInterval)) (mem_univ _) (mem_univ _)
    rw [hi] at hb
    simpa using hb
  have hv' : eVariationOn (id : unitInterval → unitInterval) univ ≤ 1 := hv
  have hl := h.2.lipschitzOnWith.comp_eVariationOn_le (s := (univ : Set unitInterval))
    (g := id) (mapsTo_univ _ _)
  simpa [length] using hl.trans (by simpa using hv')
end Bellman.Analysis





