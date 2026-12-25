import Bellman.Triangle.Diameter
import Bellman.Triangle.Lower
import Mathlib.Analysis.Normed.Affine.Convex

open Set Bellman.SO2 Bellman.General
open scoped ENNReal
namespace Bellman.Geometry

private theorem between_diameter {a b x : ℂ} (zero : det (b-a) (x-a) = 0)
    (xa : dist x a ≤ dist b a) (bx : dist b x ≤ dist b a) :
    x ∈ segment ℝ a b := by
  by_cases h : b = a
  · subst b
    have e : x = a := dist_le_zero.mp (by simpa using xa)
    rw [e]; exact left_mem_segment _ _ _
  let u := b-a
  let w := x-a
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have dn := pow_ne_zero 2 hu.ne'
  let t := dot u w / ‖u‖^2
  have eq : w = t • u := by
    change det u w = 0 at zero
    apply Complex.ext
    · simp only [Complex.smul_re,smul_eq_mul,t,div_mul_eq_mul_div,eq_div_iff dn]
      simp only [
        Complex.sq_norm,Complex.normSq_apply,dot]
      unfold det at zero
      linear_combination -u.im * zero
    · simp only [Complex.smul_im,smul_eq_mul,t,div_mul_eq_mul_div,eq_div_iff dn]
      simp only [
        Complex.sq_norm,Complex.normSq_apply,dot]
      unfold det at zero
      linear_combination u.re * zero
  have h1 : ‖w‖ ≤ ‖u‖ := by simpa only [dist_eq_norm] using xa
  have h2 : ‖u-w‖ ≤ ‖u‖ := by simpa only [u,w,sub_sub_sub_cancel_right,dist_eq_norm] using bx
  rw [eq,norm_smul,Real.norm_eq_abs] at h1
  rw [eq,show u-t • u = (1-t) • u by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs] at h2
  have h3 : |t| ≤ 1 := le_of_mul_le_mul_right (by rw [one_mul]; exact h1) hu
  have h4 : |1-t| ≤ 1 := le_of_mul_le_mul_right (by rw [one_mul]; exact h2) hu
  rw [segment_eq_image' ℝ]
  refine ⟨t,⟨by linarith [(abs_le.mp h4).2],(abs_le.mp h3).2⟩,?_⟩
  change x-a = t • (b-a) at eq
  change a + t • (b-a) = x
  rw [← eq]; abel


set_option maxHeartbeats 700000 in
/-- The endpoints come directly from the compact generating set, even
when the diameter vanishes. No compactness assumption on its hull is needed. -/
theorem degenerate_hull {S : Set ℂ} (hc : IsCompact S) (hne : S.Nonempty)
    (h : ¬full (convexHull ℝ S)) :
    ∃ a ∈ S, ∃ b ∈ S, convexHull ℝ S = convexHull ℝ ({a,b} : Set ℂ) ∧
      ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ dist b a := by
  obtain ⟨⟨b,a⟩,⟨hb,ha⟩,mx⟩ := (hc.prod hc).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  have bound (x : ℂ) (hx : x ∈ S) (y : ℂ) (hy : y ∈ S) :
      dist x y ≤ dist b a := mx (show (x,y) ∈ S ×ˢ S from ⟨hx,hy⟩)
  have pair : ({a,b} : Set ℂ) ⊆ S := by
    intro x hx
    rcases mem_insert_iff.mp hx with e|e
    · exact e.symm ▸ (show a ∈ S from ha)
    · exact (mem_singleton_iff.mp e).symm ▸ (show b ∈ S from hb)
  refine ⟨a,ha,b,hb,Set.Subset.antisymm ?_ (convexHull_mono pair),bound⟩
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro x hx
  rw [convexHull_pair]
  refine between_diameter ?_ (bound x hx a ha) (bound b hb x hx)
  by_contra bad
  exact h ⟨a,subset_convexHull ℝ S ha,b,subset_convexHull ℝ S hb,
    x,subset_convexHull ℝ S hx,bad⟩

/-- The same two hit times give the hull, exact score, closed escape
threshold, and a length bound. Constant curves are included. -/
theorem degenerate_curve (T : Forest) (γ : Curve)
    (h : ¬full (convexHull ℝ (range γ))) :
    ∃ s t : unitInterval, s ≤ t ∧
      convexHull ℝ (range γ) = segment ℝ (γ s) (γ t) ∧
      (∀ u v, dist (γ u) (γ v) ≤ dist (γ t) (γ s)) ∧
      T.m (range γ) = T.R * dist (γ t) (γ s) / T.diameter ∧
      (T.escapes (range γ) ↔ T.diameter ≤ dist (γ t) (γ s)) ∧
      ENNReal.ofReal (dist (γ t) (γ s)) ≤ length γ := by
  have hc := isCompact_range γ.continuous
  have hn := range_nonempty γ
  obtain ⟨a,⟨i,rfl⟩,b,⟨j,rfl⟩,eq,bd⟩ := degenerate_hull hc hn h
  have ordered : ∃ s t : unitInterval, s ≤ t ∧
      convexHull ℝ (range γ) = convexHull ℝ ({γ s, γ t} : Set ℂ) ∧
      dist (γ j) (γ i) = dist (γ t) (γ s) := by
    rcases le_total i j with le|le
    · exact ⟨i,j,le,eq,rfl⟩
    · exact ⟨j,i,le,by rw [Set.pair_comm]; exact eq,dist_comm _ _⟩
  obtain ⟨s,t,le,hull,distEq⟩ := ordered
  have score : T.m (range γ) = T.R * dist (γ t) (γ s) / T.diameter := by
    rw [← T.hull hc hn,hull,T.segment_score]
  refine ⟨s,t,le,by rw [hull,convexHull_pair],fun u v =>
    (bd _ (mem_range_self u) _ (mem_range_self v)).trans_eq distEq,score,?_,?_⟩
  · rw [T.criterion hc hn,score,le_div_iff₀ T.diameter_pos]
    exact ⟨fun h => le_of_mul_le_mul_left h T.pos,fun h => mul_le_mul_of_nonneg_left h T.pos.le⟩
  · simpa only [edist_dist] using eVariationOn.edist_le (γ : unitInterval → ℂ)
      (mem_univ t) (mem_univ s)

end Bellman.Geometry
