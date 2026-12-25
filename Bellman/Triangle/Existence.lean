import Bellman.Triangle.Optimization
import Bellman.Analysis.Reparam
open Set Bellman.SO2 Bellman.Analysis Filter Topology
noncomputable section
namespace Bellman.General.Forest
variable (T : Forest)

theorem unit_score (γ : Curve) (h : length γ ≤ 1) : T.m (range γ) ≤ T.D := by
  obtain ⟨η,hη,t,eq⟩ := represent γ h
  obtain ⟨_,_,_,b⟩ := T.maximum
  have a := b η hη
  rwa [eq,translate_score] at a

theorem existence : 0 < T.D ∧ T.E = T.R/T.D ∧
    ∃ γ : Curve, Rectifiable γ ∧ T.escapes (range γ) ∧ (length γ).toReal = T.E :=
  T.attained_of_unit T.unit_score

theorem continuous_E {P : Type*} [TopologicalSpace P] (F : P → Forest)
    (a : Continuous (fun p => (F p).A)) (b : Continuous (fun p => (F p).B))
    (c : Continuous (fun p => (F p).C)) : Continuous (fun p => (F p).E) := by
  have eq : (fun p => (F p).E) = (fun p => (F p).R/(F p).D) :=
    funext fun p => (F p).existence.2.1
  rw [eq]
  apply Continuous.div _ (continuous_D F a b c) (fun p => (F p).existence.1.ne')
  unfold R det
  fun_prop

theorem glue {P : Type*} [TopologicalSpace P] (F : P → Forest)
    (a : Continuous (fun p => (F p).A)) (b : Continuous (fun p => (F p).B))
    (c : Continuous (fun p => (F p).C)) (f : P → ℝ) (S : Set P) (x : P)
    (hf : ∀ p ∈ S, f p = (F p).E) : Tendsto f (𝓝[S] x) (𝓝 (F x).E) := by
  exact ((continuous_E F a b c).continuousWithinAt (s := S) (x := x)).tendsto.congr'
    (mem_of_superset self_mem_nhdsWithin (fun p hp => (hf p hp).symm))

theorem sharp_normalized {γ : Curve} (h : γ ∈ normalized) (a : T.m (range γ) = T.D) :
    (length γ).toReal = 1 := by
  have b := T.ratio_of_unit T.unit_score γ (normalized_rect h)
  rw [a] at b
  exact le_antisymm (normalized_real h)
    ((mul_le_mul_right T.existence.1).mp (by simpa using b))

end Bellman.General.Forest
