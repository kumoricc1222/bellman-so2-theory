import Bellman.Triangle.Scale
import Bellman.Triangle.Lower

open Set Bellman.SO2
open scoped ENNReal
noncomputable section
namespace Bellman.General.Forest
variable (T : Forest)

def FiniteBound (M : ℝ) := ∀ xs, full (convexHull ℝ (nodes xs)) → shortest xs →
  M*T.m (nodes xs) ≤ chainLength xs

theorem lower_E {M : ℝ} (hm : 0 ≤ M) (low : T.FiniteBound M) :
    T.R*M ≤ T.E := by
  apply le_csInf T.feasible
  rintro _ ⟨γ,hγ,he,rfl⟩
  exact T.lower hm low γ hγ he

theorem sandwich {M : ℝ} (hm : 0 ≤ M) (low : T.FiniteBound M)
    (η : Curve) (hη : Rectifiable η) (hp : 0 < T.m (range η)) :
    T.R*M ≤ T.E ∧ T.E ≤ T.R*(length η).toReal/T.m (range η) :=
  ⟨T.lower_E hm low,T.upper η hη hp⟩

theorem optimal {M : ℝ} (hm : 0 ≤ M) (low : T.FiniteBound M)
    (η : Curve) (hη : Rectifiable η) (hp : 0 < T.m (range η))
    (matchRatio : M = (length η).toReal/T.m (range η)) :
    let γ := scale (T.R/T.m (range η)) η
    T.E = T.R*M ∧ Rectifiable γ ∧ T.escapes (range γ) ∧
      (length γ).toReal = T.E ∧
      ∀ ξ : Curve, Rectifiable ξ → T.escapes (range ξ) → length γ ≤ length ξ := by
  obtain ⟨h₁,h₂⟩ := T.sandwich hm low η hη hp
  obtain ⟨hr,he,hl⟩ := T.candidate η hη hp
  rw [mul_div_assoc,← matchRatio] at h₂ hl
  have eq : T.E = T.R*M := le_antisymm h₂ h₁
  refine ⟨eq,hr,he,hl.trans eq.symm,?_⟩
  intro ξ hx hex
  exact (ENNReal.toReal_le_toReal hr hx).mp (hl.le.trans (T.lower hm low ξ hx hex))

theorem from_escaping_chains {M : ℝ} (hm : 0 ≤ M)
    (bound : ∀ xs : List ℂ, full (convexHull ℝ (nodes xs)) → shortest xs →
      ∀ c : ℝ, 0 < c → T.escapes ((fun p => c • p) '' nodes xs) →
        T.R*M ≤ c*chainLength xs) : T.FiniteBound M := by
  intro xs f hs
  have e : (nodes xs).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    obtain ⟨p,hp,_⟩ := f
    simp [h] at hp
  rcases (T.nonneg (compact_nodes xs) e).eq_or_lt with h|h
  · rw [← h,mul_zero]; exact chainLength_nonneg _
  let c := T.R/T.m (nodes xs)
  have hc : 0 < c := div_pos T.pos h
  have esc : T.escapes ((fun p => c • p) '' nodes xs) := by
    apply (T.criterion ((compact_nodes xs).image (by fun_prop)) (e.image _)).mpr
    have eq := T.similarity (compact_nodes xs) e (q := 1) (by simp) 0 hc.le
    simp only [one_mul,add_zero] at eq
    rw [eq]; unfold c; rw [div_mul_cancel₀ _ h.ne']
  have a := bound xs f hs c hc esc
  apply (mul_le_mul_left hc).mp
  calc
    _ = c*T.m (nodes xs)*M := by ring
    _ = T.R*M := by unfold c; rw [div_mul_cancel₀ _ h.ne']
    _ ≤ _ := a

end Bellman.General.Forest
