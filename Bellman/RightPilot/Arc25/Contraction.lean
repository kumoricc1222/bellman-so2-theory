import Bellman.SO2.RootBox
import Mathlib.Analysis.Normed.Group.Constructions

open Set Bellman.SO2
open scoped NNReal
namespace Bellman.RightPilot.Arc25

abbrev Vec := Fin 3 → ℝ

def slab (c r : Vec) : Set Vec := {x | ∀ i, |x i - c i| ≤ r i}

theorem slab_closed (c r : Vec) : IsClosed (slab c r) := by
  have he : slab c r = ⋂ i, {x : Vec | |x i - c i| ≤ r i} := by
    ext x
    simp [slab]
  rw [he]
  exact isClosed_iInter fun i => isClosed_le
    ((continuous_apply i).sub continuous_const |>.abs) continuous_const

theorem slab_center (c r : Vec) (hr : ∀ i, 0 ≤ r i) : c ∈ slab c r := by
  intro i
  simpa using hr i

/-- A secant with bounded absolute row sums is Lipschitz in the sup norm. -/
theorem secant_lipschitz {G : Vec → Vec} {S : Set Vec} {k : ℝ≥0}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∃ E : Fin 3 → Fin 3 → ℝ,
      (∀ i, (G x - G y) i = ∑ j, E i j * (x j - y j)) ∧
      ∀ i, ∑ j, |E i j| ≤ (k : ℝ)) : LipschitzOnWith k G S := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  obtain ⟨E, he, hb⟩ := h x hx y hy
  have hn : ‖G x - G y‖ ≤ (k : ℝ) * ‖x-y‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg k.2 (norm_nonneg _))).2
    intro i
    rw [Real.norm_eq_abs, he i]
    calc
      |∑ j, E i j * (x j-y j)| ≤ ∑ j, |E i j * (x j-y j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |E i j| * ‖x-y‖ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x-y) j)
          (abs_nonneg _)
      _ = (∑ j, |E i j|) * ‖x-y‖ := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _)
  simpa only [dist_eq_norm] using hn

/-- Coordinate-wise residual and secant bounds imply invariance of the box. -/
theorem slab_maps {G : Vec → Vec} {c r : Vec}
    (h : ∀ x ∈ slab c r, ∃ E : Fin 3 → Fin 3 → ℝ,
      (∀ i, (G x - G c) i = ∑ j, E i j * (x j-c j)) ∧
      ∀ i, |G c i-c i| + ∑ j, |E i j| * r j ≤ r i) :
    MapsTo G (slab c r) (slab c r) := by
  intro x hx i
  obtain ⟨E, he, hb⟩ := h x hx
  have he' := he i
  change G x i - G c i = _ at he'
  calc
    |G x i - c i| = |(G c i-c i) + (G x i-G c i)| := by congr 1; ring
    _ ≤ |G c i-c i| + |G x i-G c i| := abs_add_le _ _
    _ = |G c i-c i| + |∑ j, E i j * (x j-c j)| := by rw [he']
    _ ≤ |G c i-c i| + ∑ j, |E i j| * r j := by
      gcongr
      calc
        |∑ j, E i j * (x j-c j)| ≤ ∑ j, |E i j * (x j-c j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ ≤ r i := hb i

/-- Construct a root box using secant matrices directly. -/
def rootBoxOfSecants (F : ℝ → Vec → Vec) (A : Vec →+ Vec) (hA : Function.Injective A)
    (J : Set ℝ) (c r : Vec) (hr : ∀ i, 0 ≤ r i)
    (k : ℝ≥0) (hk : k < 1)
    (hm : ∀ z ∈ J, MapsTo (newtonStep A F z) (slab c r) (slab c r))
    (hs : ∀ z ∈ J, ∀ x ∈ slab c r, ∀ y ∈ slab c r, ∃ E : Fin 3 → Fin 3 → ℝ,
      (∀ i, (newtonStep A F z x - newtonStep A F z y) i =
        ∑ j, E i j * (x j-y j)) ∧ ∀ i, ∑ j, |E i j| ≤ (k : ℝ)) :
    RootBox F :=
  ⟨J, slab c r, slab_closed c r, ⟨c, slab_center c r hr⟩, A, hA, k, hk, hm,
    fun z hz => secant_lipschitz (hs z hz)⟩

end Bellman.RightPilot.Arc25
