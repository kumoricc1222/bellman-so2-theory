import Mathlib.Topology.ContinuousMap.Compact
import Bellman.SO2.Model
import Mathlib.Topology.Semicontinuous
open Bellman.SO2 Set Filter Topology
open scoped ENNReal
namespace Bellman.Analysis

theorem lsc_family {X : Type*} [TopologicalSpace X] (f : X → unitInterval → ℂ)
    (h : ∀ s, Continuous (fun x => f x s)) :
    LowerSemicontinuous (fun x => eVariationOn (f x) univ) := by
  unfold eVariationOn
  apply lowerSemicontinuous_iSup
  intro p
  apply Continuous.lowerSemicontinuous
  exact continuous_finset_sum _ fun i _ => (h _).edist (h _)

theorem lsc_length : LowerSemicontinuous length :=
  lsc_family (fun γ : Curve => γ) (fun s => by fun_prop)

theorem real_lsc {X : Type*} [TopologicalSpace X] {f : X → ℝ≥0∞}
    (h : LowerSemicontinuous f) (hf : ∀ x, f x ≠ ∞) :
    LowerSemicontinuous (fun t => (f t).toReal) := by
  intro t r hr
  by_cases b : r < 0
  · exact Eventually.of_forall (fun _ => b.trans_le ENNReal.toReal_nonneg)
  have a := h t (ENNReal.ofReal r) ((ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt b) (hf t)).mpr hr)
  filter_upwards [a] with x hx
  exact (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt b) (hf x)).mp hx

theorem initial_add (γ : Curve) (t : unitInterval) :
    eVariationOn γ (Icc 0 t) + eVariationOn γ (Icc t 1) = length γ := by
  have eq : Icc (0 : unitInterval) 1 = univ :=
    eq_univ_of_forall fun s => ⟨bot_le,le_top⟩
  simpa only [univ_inter,eq,length] using
    eVariationOn.Icc_add_Icc γ (show (0 : unitInterval) ≤ t from bot_le)
      (show t ≤ (1 : unitInterval) from le_top) (mem_univ t)

theorem continuous_initial (γ : Curve) (hγ : Rectifiable γ) :
    Continuous (fun t : unitInterval => (eVariationOn γ (Icc 0 t)).toReal) := by
  have h (S : Set unitInterval) : eVariationOn γ S ≠ ∞ :=
    ne_top_of_le_ne_top hγ (eVariationOn.mono γ (subset_univ _))
  have a : LowerSemicontinuous (fun t : unitInterval => (eVariationOn γ (Icc 0 t)).toReal) := by
    apply real_lsc _ (fun _ => h _)
    have eq (t : unitInterval) : eVariationOn γ (Icc 0 t) =
        eVariationOn (γ ∘ (fun s => min s t)) univ := by
      rw [eVariationOn.comp_eq_of_monotoneOn _ _ (fun _ _ _ _ h => min_le_min_right _ h)]
      congr 1
      ext x
      exact ⟨fun hx => ⟨x,trivial,min_eq_left hx.2⟩,by
        rintro ⟨s,_,rfl⟩; exact ⟨bot_le,min_le_right _ _⟩⟩
    simp_rw [eq]
    exact lsc_family _ (fun s => γ.continuous.comp (continuous_const.min continuous_id))
  have b : LowerSemicontinuous (fun t : unitInterval => (eVariationOn γ (Icc t 1)).toReal) := by
    apply real_lsc _ (fun _ => h _)
    have eq (t : unitInterval) : eVariationOn γ (Icc t 1) =
        eVariationOn (γ ∘ (fun s => max s t)) univ := by
      rw [eVariationOn.comp_eq_of_monotoneOn _ _ (fun _ _ _ _ h => max_le_max_right _ h)]
      congr 1
      ext x
      exact ⟨fun hx => ⟨x,trivial,max_eq_left hx.1⟩,by
        rintro ⟨s,_,rfl⟩; exact ⟨le_max_right _ _,le_top⟩⟩
    simp_rw [eq]
    exact lsc_family _ (fun s => γ.continuous.comp (continuous_const.max continuous_id))
  have add (t : unitInterval) := congrArg ENNReal.toReal (initial_add γ t)
  simp only [ENNReal.toReal_add (h _) (h _)] at add
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_order.mpr
  refine ⟨a t,?_⟩
  intro r hr
  have aux := b t ((length γ).toReal - r) (by linarith [add t])
  filter_upwards [aux] with x hx
  linarith [add x]
end Bellman.Analysis
