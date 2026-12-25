import Bellman.Certification.Mixed
import Bellman.Certification.Envelope

open Set Bellman.SO2 Bellman.General
noncomputable section
namespace Bellman.Certification

/-- Finite events suffice even when tied pieces coincide on an interval.
Only values of the true three-source score are tested. -/
theorem mixed_escape (T : Forest) {ι : Type*} [Fintype ι] (K : ι → Set ℂ)
    (hk : ∀ i, IsCompact (K i)) (hne : (⋃ i, K i).Nonempty)
    (pieces : ∀ i, (∃ p q : ℂ, K i = segment ℝ p q) ∨
      ∃ (o v : ℂ) (l r : ℝ), l ≤ r ∧ K i = arcAt o v '' Icc l r) :
    ∃ κ : Finset Coeff,
      (∀ t, ∃ x ∈ κ, T.phi (⋃ i, K i) (cis t) = phaseValue x t) ∧
      (envelopeEvents κ (-Real.pi) Real.pi).Finite ∧
      (T.escapes (⋃ i, K i) ↔
        ∀ t ∈ Icc (-Real.pi) Real.pi, t ∈ envelopeEvents κ (-Real.pi) Real.pi →
          T.R ≤ T.phi (⋃ i, K i) (cis t)) := by
  obtain ⟨κ,hκ⟩ := mixed_forms T K hk hne pieces
  have h := isCompact_iUnion hk
  have c := support_cont h hne
  have hc : Continuous (T.phi (⋃ i, K i)) :=
    ((c.comp (continuous_id.mul continuous_const)).add
      (c.comp (continuous_id.mul continuous_const))).add (c.comp (continuous_id.mul continuous_const))
  refine ⟨κ,hκ,finite_envelopeEvents _ _ _,?_⟩
  have hr : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have he := envelope_min_check (κ := κ) (m := T.R) hr (hc.comp continuous_cis).continuousOn
    (fun t _ => hκ t)
  simp only [Function.comp_apply] at he
  rw [T.criterion h hne,T.le_m h hne,← he]
  constructor
  · exact fun b t _ => b _ (norm_cis t)
  · intro b q hq
    have hq' := b q.arg ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
    simpa only [Function.comp_apply,angle_of_unit hq] using hq'

end Bellman.Certification
