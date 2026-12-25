import Bellman.Triangle.ArcWork
import Bellman.Triangle.Basic
open MeasureTheory Set Bellman.Calibration Bellman.SO2
noncomputable section
namespace Bellman.General

theorem Forest.normal_span (T : Forest) :
    Submodule.span ℝ ({T.u,T.v,T.w} : Set ℂ) = ⊤ := by
  apply top_unique
  intro x _
  have hn : det T.u T.v ≠ 0 := by rw [T.independent]; exact T.pos.ne'
  let a := det x T.v / det T.u T.v
  let b := det T.u x / det T.u T.v
  have eq : a • T.u + b • T.v = x := by
    apply Complex.ext <;> simp [a,b,Complex.real_smul] <;> field_simp <;> unfold det <;> ring
  rw [← eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem sharp_arc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (P : ℝ → ℂ) (hl : LipschitzWith 1 P) {L : ℝ} (hL : 0 ≤ L)
    (len : eVariationOn P (Icc 0 L) = ENNReal.ofReal L)
    (τ : Ω → ℝ) (v : Ω → ℂ) (hτ : Measurable τ) (ht : ∀ ω, τ ω ∈ Icc 0 L)
    (hv : Measurable v) (V : ℝ) (hb : ∀ ω, ‖v ω‖ ≤ V) (bal : (∫ ω, v ω ∂μ) = 0)
    (sharp : ∀ᵐ s ∂(volume.restrict (Ioc 0 L)),
      (∫ ω, (if s < τ ω then v ω else 0) ∂μ) = deriv P s) :
    L = ∫ ω, dot (v ω) (P (τ ω)) ∂μ := by
  rw [← arc_work P hl τ v hτ ht hv V hb bal]
  have one : (∫ _s in Ioc 0 L, (1 : ℝ)) = L := by
    simp [Real.volume_real_Ioc, hL]
  refine one.symm.trans (integral_congr_ae ?_)
  filter_upwards [arc_speed P hl hL len, sharp] with s hs he
  rw [he,dot_self,hs,one_pow]
end Bellman.General
