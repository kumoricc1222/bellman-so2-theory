import Bellman.SO2.Model

open scoped BigOperators
namespace Bellman.Calibration

/-- Convex interpolation in a real normed space preserves a ball. -/
theorem norm_interpolation_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x y : V} {R t : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖(1-t) • x + t • y‖ ≤ R := by
  calc
    _ ≤ ‖(1-t) • x‖ + ‖t • y‖ := norm_add_le _ _
    _ = (1-t)*‖x‖ + t*‖y‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    _ ≤ (1-t)*R + t*R := add_le_add
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hy ht.1)
    _ = R := by ring

/-- Checking all four endpoint differences bounds every pair of cuts
    independently varying along two segments. -/
theorem segment_difference_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x₀ x₁ y₀ y₁ : V) {R s t : ℝ}
    (h₀₀ : ‖y₀-x₀‖ ≤ R) (h₀₁ : ‖y₀-x₁‖ ≤ R)
    (h₁₀ : ‖y₁-x₀‖ ≤ R) (h₁₁ : ‖y₁-x₁‖ ≤ R)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖((1-t) • y₀ + t • y₁) - ((1-s) • x₀ + s • x₁)‖ ≤ R := by
  have ha := norm_interpolation_le h₀₀ h₀₁ hs
  have hb := norm_interpolation_le h₁₀ h₁₁ hs
  have hc := norm_interpolation_le ha hb ht
  convert hc using 1
  congr 1
  module

/-- The finite collection of certificates that survive all prefix tests. -/
def surviving {α β : Type*} [DecidableEq β] (candidates : Finset β)
    (tests : α → Finset β) : List α → Finset β
  | [] => candidates
  | a :: rest => surviving (candidates ∩ tests a) tests rest

theorem mem_surviving {α β : Type*} [DecidableEq β]
    (candidates : Finset β) (tests : α → Finset β) (l : List α) (b : β) :
    b ∈ surviving candidates tests l ↔ b ∈ candidates ∧ ∀ a ∈ l, b ∈ tests a := by
  induction l generalizing candidates with
  | nil => simp [surviving]
  | cons a l ih =>
    simp only [surviving, ih, Finset.mem_inter, List.mem_cons, forall_eq_or_imp]
    tauto

/-- A single certificate must survive every test. -/
theorem surviving_nonempty_iff {α β : Type*} [DecidableEq β]
    (candidates : Finset β) (tests : α → Finset β) (l : List α) :
    (surviving candidates tests l).Nonempty ↔
      ∃ b ∈ candidates, ∀ a ∈ l, b ∈ tests a := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, (mem_surviving _ _ _ _).mp hb⟩
  · rintro ⟨b, hb, hl⟩
    exact ⟨b, (mem_surviving _ _ _ _).mpr ⟨hb, hl⟩⟩

/-- Complementary sets of a balanced collection have opposite force. -/
theorem sum_complement_eq_neg {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] (f : ι → V) (hf : ∑ i, f i = 0) (s : Finset ι) :
    ∑ i ∈ Finset.univ \ s, f i = -(∑ i ∈ s, f i) := by
  have h := Finset.sum_sdiff (Finset.subset_univ s) (f := f)
  rw [hf] at h
  exact eq_neg_of_add_eq_zero_left h

end Bellman.Calibration
