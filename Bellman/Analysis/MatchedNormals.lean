import Bellman.Triangle.Maximum
import Bellman.Triangle.Certified
import Mathlib.Tactic.FinCases

open Set Bellman.SO2 Bellman.Analysis
noncomputable section
namespace Bellman.General.Forest

def matchedDiscrepancy (T U : Forest) (σ : Equiv.Perm (Fin 3)) :=
  (∑ j, ‖T.source 1 j - U.source 1 (σ j)‖) / 2

private theorem source_mul (T : Forest) (q : ℂ) (j : Fin 3) :
    T.source q j = q * T.source 1 j := by
  fin_cases j <;> simp [source]

theorem matched_phi (T U : Forest) (σ : Equiv.Perm (Fin 3))
    {γ : Curve} (hg : γ ∈ normalized) {q : ℂ} (hq : ‖q‖ = 1) :
    |T.phi (range γ) q - U.phi (range γ) q| ≤ T.matchedDiscrepancy U σ := by
  have b : ∀ p ∈ range γ, ‖p‖ ≤ 1/2 := by
    rintro _ ⟨t,rfl⟩
    exact normalized_bounded hg t
  have d (x y : ℂ) := support_diff (isCompact_range γ.continuous)
    (range_nonempty _) b (q*x) (q*y)
  simp only [← mul_sub,norm_mul,hq,one_mul,mul_one_div] at d
  rw [← T.sum_support,← U.sum_support,← Equiv.sum_comp σ (fun j => support (range γ) (U.source q j)),
    ← Finset.sum_sub_distrib,matchedDiscrepancy,Finset.sum_div]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [T.source_mul q,U.source_mul q]
  exact abs_sub_le_iff.mpr ⟨d _ _,by rw [norm_sub_rev]; exact d _ _⟩

theorem matched_score (T U : Forest) (σ : Equiv.Perm (Fin 3))
    {γ : Curve} (hg : γ ∈ normalized) :
    |T.m (range γ) - U.m (range γ)| ≤ T.matchedDiscrepancy U σ := by
  have h := isCompact_range γ.continuous
  have e : (range γ).Nonempty := range_nonempty _
  obtain ⟨q,hq,eq,bq⟩ := T.minimum h e
  obtain ⟨r,hr,er,br⟩ := U.minimum h e
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (T.matched_phi U σ hg hq),
    abs_le.mp (T.matched_phi U σ hg hr),bq r hr,br q hq]

theorem matched_stability (T U : Forest) (σ : Equiv.Perm (Fin 3)) :
    |T.D - U.D| ≤ T.matchedDiscrepancy U σ := by
  obtain ⟨γ,hg,eq,bg⟩ := T.maximum
  obtain ⟨η,he,ee,be⟩ := U.maximum
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (T.matched_score U σ hg),
    abs_le.mp (T.matched_score U σ he),bg η he,be γ hg]

end Bellman.General.Forest
