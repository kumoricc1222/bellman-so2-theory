import Bellman.Geometry.Perturb

open Set
open scoped Classical
namespace Bellman.Geometry
open Bellman.SO2

/-- A contact maximal in the tangential direction can be exposed by a
counterclockwise tilt. The clockwise version uses the reversed tangent. -/
theorem expose_contact_side {S : Set ℂ} (hS : S.Finite) {t s : ℝ} {x : ℂ}
    (hs : s = 1 ∨ s = -1) (hx : SupportsOn S (cis t) x)
    (ht : ∀ y ∈ S, y ≠ x → dot (cis t) y = dot (cis t) x →
      s * dot (Complex.I * cis t) y < s * dot (Complex.I * cis t) x) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, StrictSupportOn S (cis (t+s*ε)) x :=
  strict_support_after_tilt hS hs hx ht


/-- The two ends of a supporting face can be separated in angular order
using one common positive tilt. The strict tangential hypotheses select the
actual ends and exclude a conflicting order at the same angle. -/
theorem separate_face_contacts {S : Set ℂ} (hS : S.Finite) {t : ℝ} {x y : ℂ}
    (hx : SupportsOn S (cis t) x) (hy : SupportsOn S (cis t) y)
    (hl : ∀ z ∈ S, z ≠ x → dot (cis t) z = dot (cis t) x →
      dot (Complex.I * cis t) x < dot (Complex.I * cis t) z)
    (hr : ∀ z ∈ S, z ≠ y → dot (cis t) z = dot (cis t) y →
      dot (Complex.I * cis t) z < dot (Complex.I * cis t) y) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      StrictSupportOn S (cis (t-ε)) x ∧ StrictSupportOn S (cis (t+ε)) y := by
  obtain ⟨a,ha,ha'⟩ := strict_support_after_tilt hS (s := -1) (Or.inr rfl) hx
    (fun z hz hzx he => by simpa using hl z hz hzx he)
  obtain ⟨b,hb,hb'⟩ := strict_support_after_tilt hS (s := 1) (Or.inl rfl) hy
    (fun z hz hzy he => by simpa using hr z hz hzy he)
  refine ⟨min a b, lt_min ha hb, fun ε hε => ?_⟩
  have h₁ := ha' ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have h₂ := hb' ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  simpa only [neg_one_mul, one_mul, sub_eq_add_neg] using And.intro h₁ h₂
end Bellman.Geometry
