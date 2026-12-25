import Bellman.Triangle.Sharp
import Bellman.Triangle.Certified
open MeasureTheory Set Bellman.Calibration Bellman.SO2
noncomputable section
namespace Bellman.General.Forest
variable (T : Forest)

/-- The joint source-time distribution may split any contact. Its projection
onto rotation and side is the original rotation measure times counting measure,
specified by the two integral identities for continuous test functions. -/
theorem contact_length {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [IsFiniteMeasure π]
    (μ : Measure ℂ) [IsFiniteMeasure μ]
    (P : ℝ → ℂ) (hl : LipschitzWith 1 P) {L : ℝ} (hL : 0 ≤ L)
    (len : eVariationOn P (Icc 0 L) = ENNReal.ofReal L)
    (τ : Ω → ℝ) (hτ : Measurable τ) (ht : ∀ ω, τ ω ∈ Icc 0 L)
    (q : Ω → ℂ) (j : Ω → Fin 3) (unit : ∀ ω, ‖q ω‖ = 1)
    (hv : Measurable (fun ω => T.source (q ω) (j ω)))
    (lawC : ∀ f : ℂ → Fin 3 → ℂ, (∀ i, Continuous (fun r => f r i)) →
      (∫ ω, f (q ω) (j ω) ∂π) = ∫ r, ∑ i, f r i ∂μ)
    (lawR : ∀ f : ℂ → Fin 3 → ℝ, (∀ i, Continuous (fun r => f r i)) →
      (∫ ω, f (q ω) (j ω) ∂π) = ∫ r, ∑ i, f r i ∂μ)
    (contact : ∀ᵐ ω ∂π, dot (T.source (q ω) (j ω)) (P (τ ω)) =
      support (P '' Icc 0 L) (T.source (q ω) (j ω)))
    (tight : ∀ᵐ r ∂μ, T.phi (P '' Icc 0 L) r = T.R)
    (sharp : ∀ᵐ s ∂(volume.restrict (Ioc 0 L)),
      (∫ ω, (if s < τ ω then T.source (q ω) (j ω) else 0) ∂π) = deriv P s) :
    L = T.R * μ.real univ := by
  have c : ∀ i, Continuous (fun r => T.source r i) := by
    intro i
    fin_cases i <;> simp [source] <;> fun_prop
  have bal : (∫ ω, T.source (q ω) (j ω) ∂π) = 0 := by
    rw [lawC T.source c]
    simp [T.sum_source]
  have bd : ∀ ω, ‖T.source (q ω) (j ω)‖ ≤ ‖T.u‖ + ‖T.v‖ + ‖T.w‖ := by
    intro ω
    generalize j ω = i
    fin_cases i <;> simp [source,norm_mul,unit] <;>
      linarith [norm_nonneg T.u,norm_nonneg T.v,norm_nonneg T.w]
  have k : IsCompact (P '' Icc 0 L) := isCompact_Icc.image hl.continuous
  have e : (P '' Icc 0 L).Nonempty := ⟨P 0,0,⟨le_rfl,hL⟩,rfl⟩
  rw [sharp_arc (μ := π) P hl hL len τ _ hτ ht hv _ bd bal sharp,integral_congr_ae contact]
  rw [lawR (fun r i => support (P '' Icc 0 L) (T.source r i))
    (fun i => (support_cont k e).comp (c i))]
  simp_rw [T.sum_support]
  rw [integral_congr_ae tight,integral_const,smul_eq_mul,mul_comm]

end Bellman.General.Forest
