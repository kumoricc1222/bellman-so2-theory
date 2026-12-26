import Bellman.RightPilot.Arc25.Event
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic

open Set Filter
open scoped Topology

namespace Bellman.RightPilot.Arc25

/-- Incompatible one-sided secant bounds rule out differentiability. -/
theorem not_differentiable_of_corner_secants {f : ℝ → ℝ} {c l r : ℝ}
    (hlr : r < l)
    (hl : ∀ᶠ x in 𝓝[<] c, l * (c-x) ≤ f c - f x)
    (hr : ∀ᶠ x in 𝓝[>] c, f x - f c ≤ r * (x-c)) :
    ¬ DifferentiableAt ℝ f c := by
  intro hf
  have ht : Tendsto (slope f c) (𝓝[≠] c) (𝓝 (deriv f c)) :=
    hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
  have htL := ht.mono_left (nhdsLT_le_nhdsNE c)
  have htR := ht.mono_left (nhdsGT_le_nhdsNE c)
  have hL : l ≤ deriv f c := by
    apply ge_of_tendsto htL
    filter_upwards [hl, self_mem_nhdsWithin] with x hx hxc
    rw [slope_def_field]
    apply (le_div_iff_of_neg (sub_neg.mpr hxc)).2
    linarith only [hx]
  have hR : deriv f c ≤ r := by
    apply le_of_tendsto htR
    filter_upwards [hr, self_mem_nhdsWithin] with x hx hxc
    rw [slope_def_field]
    exact (div_le_iff₀ (sub_pos.mpr hxc)).2 hx
  exact (not_le_of_gt hlr) (hL.trans hR)

/-- A function touching two upper bounds at the junction inherits the left
and right secant estimates of the respective bounds. -/
theorem not_differentiable_of_touching_bounds {f A B : ℝ → ℝ} {c l r : ℝ}
    (hlr : r < l) (hA : f c = A c) (hB : f c = B c)
    (hf : ∀ᶠ x in 𝓝 c, f x ≤ A x ∧ f x ≤ B x)
    (hl : ∀ᶠ x in 𝓝[<] c, l * (c-x) ≤ A c - A x)
    (hr : ∀ᶠ x in 𝓝[>] c, B x - B c ≤ r * (x-c)) :
    ¬ DifferentiableAt ℝ f c := by
  apply not_differentiable_of_corner_secants hlr
  · filter_upwards [hl, hf.filter_mono nhdsWithin_le_nhds] with x hx hfx
    rw [hA]
    linarith only [hx, hfx.1]
  · filter_upwards [hr, hf.filter_mono nhdsWithin_le_nhds] with x hx hfx
    rw [hB]
    linarith only [hx, hfx.2]

/-- The lower envelope has a corner whenever the bounds cross with a gap
between their indicated one-sided secant slopes. -/
theorem min_not_differentiable_of_secants {A B : ℝ → ℝ} {c l r : ℝ}
    (hlr : r < l) (he : A c = B c)
    (hl : ∀ᶠ x in 𝓝[<] c, l * (c-x) ≤ A c - A x)
    (hr : ∀ᶠ x in 𝓝[>] c, B x - B c ≤ r * (x-c)) :
    ¬ DifferentiableAt ℝ (fun x => min (A x) (B x)) c := by
  apply not_differentiable_of_touching_bounds (f := fun x => min (A x) (B x))
    (A := A) (B := B) hlr (min_eq_left he.le) (min_eq_right he.ge)
  · exact Filter.Eventually.of_forall fun x => ⟨min_le_left _ _, min_le_right _ _⟩
  · exact hl
  · exact hr

open Bellman.Specialization Bellman.SO2.S26
open Bellman.RightPilot.Arc25.Atlas

private theorem crossing_left_secant :
    ∀ᶠ x in 𝓝[<] crossing,
      (41/100:ℝ)*(crossing-x) ≤ arcLength crossing - arcLength x := by
  have hn : Ioo (2377/10000:ℝ) (119/500) ∈ 𝓝 crossing :=
    Ioo_mem_nhds crossing_spec.1.1 crossing_spec.1.2
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with x hx hxc
  exact arc_lower_secant (by linarith only [hx.1]) hxc.le crossing_spec.1.2.le

private theorem crossing_right_secant :
    ∀ᶠ x in 𝓝[>] crossing,
      totalLength x - totalLength crossing ≤ (2/5:ℝ)*(x-crossing) := by
  have hn : Ioo (2377/10000:ℝ) (119/500) ∈ 𝓝 crossing :=
    Ioo_mem_nhds crossing_spec.1.1 crossing_spec.1.2
  filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with x hx hxc
  exact totalLength_upper_secant ⟨crossing_spec.1.1.le,crossing_spec.1.2.le⟩
    ⟨hx.1.le,hx.2.le⟩ hxc.le

/-- The two feasible lengths have a genuine corner at their crossing. -/
theorem min_lengths_not_differentiable :
    ¬ DifferentiableAt ℝ (fun x => min (arcLength x) (totalLength x)) crossing :=
  min_not_differentiable_of_secants (by norm_num : (2/5:ℝ) < 41/100)
    crossing_spec.2 crossing_left_secant crossing_right_secant

/-- The value function has the same obstruction if the upper envelope is attained
at the crossing. This hypothesis requires the matching lower bound. -/
theorem value_not_differentiable_of_eq
    (he : value crossing = min (arcLength crossing) (totalLength crossing)) :
    ¬ DifferentiableAt ℝ value crossing := by
  apply not_differentiable_of_touching_bounds (by norm_num : (2/5:ℝ) < 41/100)
    (he.trans (min_eq_left (le_of_eq crossing_spec.2)))
    (he.trans (min_eq_right (le_of_eq crossing_spec.2.symm)))
  · have hn : Ioo (2377/10000:ℝ) (119/500) ∈ 𝓝 crossing :=
      Ioo_mem_nhds crossing_spec.1.1 crossing_spec.1.2
    filter_upwards [hn] with x hx
    have hv := value_le_min (by linarith only [hx.1] : (1/5:ℝ) ≤ x) hx.2.le
    exact ⟨hv.trans (min_le_left _ _), hv.trans (min_le_right _ _)⟩
  · exact crossing_left_secant
  · exact crossing_right_secant

end Bellman.RightPilot.Arc25
