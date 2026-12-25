import Bellman.Triangle.Directed

open Set MeasureTheory Bellman.SO2
open scoped Pointwise
noncomputable section
namespace Bellman.General
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Split the load of one vertex at any position of its ordered source
block. E precedes the position, A is the group of atoms at that position.
Taking θ < t and θ = t on the block gives an angular origin. The two
pieces may use different fractions at each source of the same angle. -/
theorem split_origin (μ : Measure Ω) (v : Ω → ℂ) (hv : Integrable v μ)
    {E A : Set Ω} (he : MeasurableSet E) (ha : MeasurableSet A) (dis : Disjoint E A)
    (f : Ω → ℝ) (hf : Measurable f) (bd : ∀ w, f w ∈ Icc (0 : ℝ) 1) :
    let L := E.indicator v + A.indicator (fun w => f w • v w)
    let R := (E ∪ A)ᶜ.indicator v + A.indicator (fun w => (1 - f w) • v w)
    Integrable L μ ∧ Integrable R μ ∧ (∫ w, L w ∂μ) + (∫ w, R w ∂μ) = ∫ w, v w ∂μ := by
  intro L R
  have part : Integrable (fun w => f w • v w) μ := by
    apply hv.norm.mono' (hf.aestronglyMeasurable.smul hv.aestronglyMeasurable)
    filter_upwards [] with w
    rw [norm_smul,Real.norm_of_nonneg (bd w).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (bd w).2
  have hL : Integrable L μ := (hv.indicator he).add (part.indicator ha)
  have add : L + R = v := by
    funext w
    by_cases hw : w ∈ E
    · have hw' := Set.disjoint_left.mp dis hw
      simp [L,R,hw,hw']
    by_cases hw' : w ∈ A
    · simp [L,R,hw,hw',sub_smul]
    simp [L,R,hw,hw']
  have hR : Integrable R μ := by
    rw [show R = v - L by rw [← add]; abel]
    exact hv.sub hL
  exact ⟨hL,hR,by rw [← integral_add hL hR]; exact congrArg (fun g : Ω → ℂ => ∫ w, g w ∂μ) add⟩

/-- From inside x, reach a later cut through the rest of x and the
suffix up to that cut, or an earlier cut via the wrap and old prefix.
Both computations give the original cumulative force minus one offset. -/
theorem split_rebase (μ : Measure Ω) (F : ℂ → Ω → ℂ) (p s : List ℂ) (x : ℂ)
    (bal : G μ F (p ++ x :: s) = 0) (L R : ℂ)
    (split : L + R = ∫ w, F x w ∂μ) :
    let o := G μ F p + L
    (∀ a b, s = a ++ b → R + G μ F a = G μ F (p ++ x :: a) - o) ∧
    (∀ a b, p = a ++ b → R + G μ F s + G μ F a = G μ F a - o) ∧
    R + G μ F s + G μ F p + L = 0 := by
  intro o
  have z : G μ F p + (L+R + G μ F s) = 0 := by
    simpa only [G,List.map_append,List.map_cons,List.sum_append,List.sum_cons,← split] using bal
  constructor
  · intro a b _
    simp only [o,G,List.map_append,List.map_cons,List.sum_append,List.sum_cons,← split]
    abel
  constructor
  · intro a b _
    unfold o
    rw [show R + G μ F s = -(G μ F p + L) by
      rw [eq_neg_iff_add_eq_zero]; calc
        _ = G μ F p + (L+R + G μ F s) := by abel
        _ = 0 := z]
    abel
  · calc
      _ = G μ F p + (L+R + G μ F s) := by abel
      _ = 0 := z

theorem envelope_difference (s t : Set ℂ) :
    convexHull ℝ s - convexHull ℝ t = convexHull ℝ (s - t) :=
  (convexHull_sub (R := ℝ) s t).symm

end Bellman.General
