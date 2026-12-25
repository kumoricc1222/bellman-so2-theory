import Bellman.Triangle.Existence
import Bellman.Analysis.ArcParameter

open Set Bellman.SO2 Bellman.Analysis Filter Topology
noncomputable section
namespace Bellman.General.Forest

theorem normalize_optimal (T : Forest) (γ : Curve) (hr : Rectifiable γ)
    (he : T.escapes (range γ)) (hl : (length γ).toReal = T.E) :
    ∃ η ∈ normalized, T.m (range η) = T.D ∧
      ∃ t : ℂ, range η = (fun p => p+t) '' range (scale T.E⁻¹ γ) := by
  have dp := T.existence.1
  have ep : 0 < T.E := by rw [T.existence.2.1]; exact div_pos T.pos dp
  have h : length (scale T.E⁻¹ γ) ≤ 1 := by
    rw [scale_length γ (inv_pos.mpr ep)]
    have a := ENNReal.ofReal_toReal hr
    rw [hl] at a
    rw [← a,← ENNReal.ofReal_mul (inv_nonneg.mpr ep.le),inv_mul_cancel₀ ep.ne',ENNReal.ofReal_one]
  obtain ⟨η,hn,t,ht⟩ := represent _ h
  refine ⟨η,hn,?_,t,ht⟩
  obtain ⟨_,_,_,mx⟩ := T.maximum
  apply (mx η hn).antisymm
  rw [ht,T.translate_score,T.scale_score γ (inv_nonneg.mpr ep.le),le_inv_mul_iff₀ ep]
  rw [T.existence.2.1,div_mul_cancel₀ _ dp.ne']
  exact (T.criterion (isCompact_range γ.continuous) (range_nonempty _)).mp he

/-- A sequence of original optimizers admits a uniformly convergent
normalized subsequence. The limit rescaled by E is itself optimal. -/
theorem optimal_subsequence (T : Forest) (F : ℕ → Forest) (γ : ℕ → Curve)
    (hf : Tendsto (fun n => (F n).discrepancy T) atTop (𝓝 0))
    (hr : ∀ n, Rectifiable (γ n)) (he : ∀ n, (F n).escapes (range (γ n)))
    (hl : ∀ n, (length (γ n)).toReal = (F n).E) :
    ∃ (v : ℕ → Curve) (t : ℕ → ℂ) (η : Curve) (φ : ℕ → ℕ),
      (∀ n, v n ∈ normalized ∧ range (v n) =
        (fun p => p+t n) '' range (scale (F n).E⁻¹ (γ n))) ∧
      StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 η) ∧ η ∈ normalized ∧
      T.m (range η) = T.D ∧ Rectifiable (scale T.E η) ∧
      T.escapes (range (scale T.E η)) ∧ (length (scale T.E η)).toReal = T.E := by
  choose v hv hmax t ht using fun n => (F n).normalize_optimal _ (hr n) (he n) (hl n)
  obtain ⟨η,hn,hm,φ,hφ,lim⟩ := T.limit_maximizer F v hf hv hmax
  have dp := T.existence.1
  have ep : 0 < T.E := by rw [T.existence.2.1]; exact div_pos T.pos dp
  refine ⟨v,t,η,φ,fun n => ⟨hv n,ht n⟩,hφ,lim,hn,hm,scale_rect (normalized_rect hn) ep,?_,?_⟩
  · apply (T.criterion (isCompact_range (scale T.E η).continuous) (range_nonempty _)).mpr
    rw [T.scale_score η ep.le,hm,T.existence.2.1,div_mul_cancel₀ _ dp.ne']
  · rw [scale_real η ep,T.sharp_normalized hn hm,mul_one]

end Bellman.General.Forest
