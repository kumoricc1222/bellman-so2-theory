import Bellman.RightPilot.Arc25.Matrix

open Set Bellman.SO2
open scoped NNReal
namespace Bellman.RightPilot.Arc25

/-- Uniform certificate for a parametrized three-dimensional root box. -/
theorem root_criterion (F : ℝ → Vec → Vec) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (J : Set ℝ) (z₀ : ℝ) (c r e : Vec) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.det ≠ 0) (hr : ∀ i, 0 ≤ r i) (he : ∀ i, 0 ≤ e i)
    (h : ℝ) (hh : ∀ z ∈ J, |z-z₀| ≤ h)
    (k : ℝ≥0) (hk : k < 1)
    (hsec : ∀ z ∈ J, ∀ x ∈ slab c r, ∀ y ∈ slab c r,
      ∃ L : Matrix (Fin 3) (Fin 3) ℝ,
        (∀ i, Secant x y (L i) (F z x i) (F z y i)) ∧
        ∀ i j, |(1-Q*L) i j| ≤ M i j)
    (hpar : ∀ z ∈ J, ∃ d : Vec, (∀ i, F z c i - F z₀ c i = d i * (z-z₀)) ∧
      ∀ i, |Q.mulVec d i| ≤ e i)
    (hcenter : ∀ i, |Q.mulVec (F z₀ c) i| + e i*h + ∑ j, M i j*r j ≤ r i)
    (hrow : ∀ i, ∑ j, M i j ≤ (k : ℝ)) :
    ∀ z ∈ J, ∃! x, x ∈ slab c r ∧ F z x = 0 := by
  let A := preconditioner Q
  let G := newtonStep A F
  have hcert (z : ℝ) (hz : z ∈ J) (x : Vec) (hx : x ∈ slab c r)
      (y : Vec) (hy : y ∈ slab c r) :
      ∃ E : Fin 3 → Fin 3 → ℝ,
        (∀ i, (G z x - G z y) i = ∑ j, E i j * (x j-y j)) ∧
        ∀ i j, |E i j| ≤ M i j := by
    obtain ⟨L, hl, hb⟩ := hsec z hz x hx y hy
    exact ⟨fun i j => (if i = j then 1 else 0) - (Q*L) i j,
      fun i => newton_secant Q L F z x y hl i, by
        intro i j
        simpa only [Matrix.sub_apply, Matrix.one_apply] using hb i j⟩
  have hres (z : ℝ) (hz : z ∈ J) (i : Fin 3) :
      |G z c i - c i| ≤ |Q.mulVec (F z₀ c) i| + e i*h := by
    obtain ⟨d, hpz, hd⟩ := hpar z hz
    have hp := center_drift Q F z z₀ c d hpz i
    have hp' : G z c i - c i =
        -(Q.mulVec (F z₀ c) i) - Q.mulVec d i * (z-z₀) := by
      change G z c i - G z₀ c i = _ at hp
      have : G z₀ c i = c i - Q.mulVec (F z₀ c) i := rfl
      change G z c i - G z₀ c i = -(Q.mulVec d i)*(z-z₀) at hp
      linarith
    rw [hp']
    calc
      _ ≤ |-(Q.mulVec (F z₀ c) i)| + |Q.mulVec d i * (z-z₀)| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_neg, abs_mul]
        exact add_le_add_left
          (mul_le_mul (hd i) (hh z hz) (abs_nonneg _) (he i)) _
  let B : RootBox F := rootBoxOfSecants F A (preconditioner_injective Q hQ)
    J c r hr k hk
    (by
      intro z hz
      apply slab_maps
      intro x hx
      obtain ⟨E, heq, hb⟩ := hcert z hz x hx c (slab_center c r hr)
      refine ⟨E, heq, ?_⟩
      intro i
      calc
        _ ≤ (|Q.mulVec (F z₀ c) i| + e i*h) + ∑ j, M i j*r j := by
          apply add_le_add (hres z hz i)
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb i j) (hr j)
        _ ≤ _ := hcenter i)
    (by
      intro z hz x hx y hy
      obtain ⟨E, heq, hb⟩ := hcert z hz x hx y hy
      exact ⟨E, heq, fun i => (Finset.sum_le_sum fun j _ => hb i j).trans (hrow i)⟩)
  intro z hz
  exact B.existsUnique hz

end Bellman.RightPilot.Arc25
