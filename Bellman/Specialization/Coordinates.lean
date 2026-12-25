import Bellman.Specialization.Transfer

open Set Bellman.SO2 Bellman.General
open scoped ComplexConjugate
noncomputable section
namespace Bellman.Specialization

/-- Old clockwise operators are the conjugates of both rotations. -/
theorem old_operators (a b : ℝ) (n : ℂ) :
    conj (firstNormal a b * conj n) = (-b:ℂ) * n - (a:ℂ) * (Complex.I*n) ∧
    conj (secondNormal a b * conj n) = (-a:ℂ) * n + (b:ℂ) * (Complex.I*n) := by
  constructor <;> apply Complex.ext <;> simp [firstNormal,secondNormal] <;> ring

/-- Coordinate conjugation acts on both sets and on the placement.
It does not grant separate reflection of the route. -/
theorem simultaneous_coordinates (S U : Set ℂ) :
    (∃ q : ℂ, ‖q‖ = 1 ∧ ∃ t : ℂ, S ⊆ (fun p => q*p+t) '' U) ↔
    (∃ q : ℂ, ‖q‖ = 1 ∧ ∃ t : ℂ, conj '' S ⊆ (fun p => q*p+t) '' (conj '' U)) := by
  constructor
  · rintro ⟨q,hq,t,h⟩
    refine ⟨conj q,by simpa using hq,conj t,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨x,hx,rfl⟩ := h hp
    exact ⟨conj x,⟨x,hx,rfl⟩,by simp⟩
  · rintro ⟨q,hq,t,h⟩
    refine ⟨conj q,by simpa using hq,conj t,?_⟩
    intro p hp
    obtain ⟨_,⟨x,hx,rfl⟩,e⟩ := h (mem_image_of_mem _ hp)
    exact ⟨x,hx,by simpa using congrArg (fun z : ℂ => conj z) e⟩

theorem conjugate_length (γ : Curve) :
    length ⟨fun t => conj (γ t),γ.continuous.star⟩ = length γ := by
  unfold length eVariationOn
  congr 1
  funext p
  apply Finset.sum_congr rfl
  intro i _
  simp [edist_dist,dist_eq_norm,← map_sub]

end Bellman.Specialization
