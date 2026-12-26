import Bellman.RightPilot.Arc25.Gap
import Bellman.SO2.SupportTilt

open Set Bellman.SO2
open scoped ComplexConjugate
namespace Bellman.RightPilot.Arc25.Gap
noncomputable section

def unturn (φ : ℝ) (v : ℂ) := cis (-φ) * v

theorem unturn_dist (φ : ℝ) (x y : ℂ) : ‖unturn φ x - unturn φ y‖ = ‖x-y‖ := by
  unfold unturn
  rw [← mul_sub,norm_mul,norm_cis,one_mul]

private theorem conj_cis_neg (φ : ℝ) : conj (cis (-φ)) = cis φ := by
  apply Complex.ext <;> simp [cis_re,cis_im,Real.cos_neg,Real.sin_neg]

private theorem unturn_dot (φ : ℝ) (v x : ℂ) :
    dot v (unturn φ x) = dot (cis φ * v) x := by
  unfold unturn
  rw [dot_mul_right,conj_cis_neg]

private theorem support_unturn (φ : ℝ) (K : Set ℂ) (v : ℂ) :
    support (unturn φ '' K) v = support K (cis φ * v) := by
  unfold support
  have he : dot v '' (unturn φ '' K) = dot (cis φ * v) '' K := by
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,(unturn_dot φ v x).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨unturn φ x,⟨x,hx,rfl⟩,unturn_dot φ v x⟩
  rw [he]

theorem unturn_cost {z m : ℝ} {K : Set ℂ} (hK : Bornology.IsBounded K)
    (hne : K.Nonempty)
    (hl : ∀ v : ℂ, ‖v‖ = 1 → m ≤ supportCost (legA z) (legB z) K v) (φ : ℝ) :
    ∀ v : ℂ, ‖v‖ = 1 → m ≤ supportCost (legA z) (legB z) (unturn φ '' K) v := by
  intro v hv
  have h := hl (cis φ * v) (by rw [norm_mul,norm_cis,hv,mul_one])
  simpa only [supportCost,support_unturn,mul_left_comm,mul_assoc] using h

theorem unturn_support {K : Set ℂ} {φ β : ℝ} {v : ℂ} (hv : v ∈ K)
    (hs : SupportsOn K (cis (φ+β)) v) :
    unturn φ v ∈ unturn φ '' K ∧
      ∀ y ∈ unturn φ '' K, dot (cis β) y ≤ dot (cis β) (unturn φ v) := by
  refine ⟨⟨v,hv,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [unturn_dot,unturn_dot,← cis_add]
  exact hs y hy

end
end Bellman.RightPilot.Arc25.Gap
