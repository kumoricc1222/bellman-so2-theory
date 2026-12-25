import Bellman.SO2.GeometricBoundaryOrder
import Bellman.SO2.ExtremeTraversal
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Extreme points of a finite convex hull can each be assigned a strict
supporting direction and sorted by its argument. -/

namespace Bellman.SO2

open Set

private theorem linear_eq_dot (f : ℂ →L[ℝ] ℝ) (y : ℂ) :
    f y = dot ⟨f 1, f Complex.I⟩ y := by
  have hy : y = y.re • (1 : ℂ) + y.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  calc
    f y = f (y.re • (1 : ℂ) + y.im • Complex.I) := congrArg f hy
    _ = dot ⟨f 1, f Complex.I⟩ y := by
      rw [map_add, map_smul, map_smul]
      simp only [dot, smul_eq_mul]
      ring

/-- Any extreme vertex in the hull of a finite set admits a direction in
which it is the unique maximizing vertex. -/
theorem exists_strict_direction {S : Set ℂ} (hS : S.Finite) {x : ℂ}
    (hx : x ∈ (convexHull ℝ S).extremePoints ℝ) :
    ∃ θ ∈ Ioc (-Real.pi) Real.pi, ∀ y ∈ convexHull ℝ S, y ≠ x →
      dot (cis θ) y < dot (cis θ) x := by
  let K := convexHull ℝ S
  let J := convexHull ℝ (S \ {x})
  have hxJ : x ∉ J := by
    have h := ((convex_convexHull ℝ S).mem_extremePoints_iff_mem_diff_convexHull_diff.mp hx).2
    have hsub : S \ {x} ⊆ K \ {x} := fun y hy => ⟨subset_convexHull ℝ S hy.1, hy.2⟩
    exact fun hm => h (convexHull_mono hsub hm)
  obtain ⟨f, t, hf, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (S \ {x}))
    ((hS.subset diff_subset).isCompact_convexHull.isClosed) hxJ
  let n : ℂ := ⟨f 1, f Complex.I⟩
  have hn (y : ℂ) : f y = dot n y := linear_eq_dot f y
  have hS' : ∀ y ∈ S, y ≠ x → f y < f x :=
    fun y hy hne => (hf y (show y ∈ J from subset_convexHull ℝ (S \ {x}) (show y ∈ S \ {x} from ⟨hy, hne⟩))).trans hfx
  let H := {y : ℂ | f y ≤ f x ∧ (f y = f x → y = x)}
  have hconv : Convex ℝ H := by
    intro u hu v hv a b ha hb hab
    change f u ≤ f x ∧ (f u = f x → u = x) at hu
    change f v ≤ f x ∧ (f v = f x → v = x) at hv
    change f (a • u+b • v) ≤ f x ∧ (f (a • u+b • v) = f x → a • u+b • v = x)
    rw [map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    have hau := mul_le_mul_of_nonneg_left hu.1 ha
    have hbv := mul_le_mul_of_nonneg_left hv.1 hb
    have hadd : a*f x+b*f x = f x := by rw [← add_mul, hab, one_mul]
    refine ⟨by linarith only [hau,hbv,hadd], fun h => ?_⟩
    have hA : a*f u = a*f x := by linarith only [h,hau,hbv,hadd]
    have hB : b*f v = b*f x := by linarith only [h,hau,hbv,hadd]
    by_cases ha₀ : a = 0
    · have hb₁ : b = 1 := by linarith only [hab,ha₀]
      have hb₀ : b ≠ 0 := by simp [hb₁]
      simpa [ha₀,hb₁] using hv.2 (mul_left_cancel₀ hb₀ hB)
    by_cases hb₀ : b = 0
    · have ha₁ : a = 1 := by linarith only [hab,hb₀]
      simpa [hb₀,ha₁] using hu.2 (mul_left_cancel₀ ha₀ hA)
    rw [hu.2 (mul_left_cancel₀ ha₀ hA), hv.2 (mul_left_cancel₀ hb₀ hB), ← add_smul, hab, one_smul]
  have hhalf : K ⊆ H := by
    apply convexHull_min _ hconv
    intro y hy
    change f y ≤ f x ∧ (f y = f x → y = x)
    by_cases h : y = x
    · simp [h]
    · exact ⟨(hS' y hy h).le, fun hh => ((hS' y hy h).ne hh).elim⟩
  have hstrict (y : ℂ) (hy : y ∈ K) (hyx : y ≠ x) : f y < f x := by
    have h : f y ≤ f x ∧ (f y = f x → y = x) := hhalf hy
    exact lt_of_le_of_ne h.1 (fun hh => hyx (h.2 hh))
  by_cases hzero : n = 0
  · refine ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, fun y hy hyx => ?_⟩
    have hs := hstrict y hy hyx
    rw [hn y, hn x, hzero] at hs
    simp [dot] at hs
  · refine ⟨n.arg, Complex.arg_mem_Ioc n, fun y hy hyx => ?_⟩
    have hd : (‖n‖ : ℝ) • cis n.arg = n := by
      simpa only [cis, Complex.real_smul] using Complex.norm_mul_exp_arg_mul_I n
    have hl := hstrict y hy hyx
    rw [hn y, hn x, ← hd, smul_dot, smul_dot] at hl
    exact lt_of_mul_lt_mul_left hl (norm_nonneg _)

/-- A finite list of distinct extreme vertices has a counterclockwise listing
obtained from strictly supporting directions. -/
theorem exists_oriented_boundary {S : Set ℂ} (hS : S.Finite) {xs : List ℂ}
    (hn : xs.Nodup) (he : ∀ y ∈ xs, y ∈ (convexHull ℝ S).extremePoints ℝ) :
    ∃ boundary : List ℂ, boundary.Perm xs ∧ OrientedBoundary boundary := by
  classical
  let K := convexHull ℝ S
  let θ (x : ℂ) : ℝ :=
    if h : x ∈ xs then Classical.choose (exists_strict_direction hS (he x h)) else 0
  have hθ (x : ℂ) (hx : x ∈ xs) :
      θ x ∈ Ioc (-Real.pi) Real.pi ∧
        ∀ y ∈ K, y ≠ x → dot (cis (θ x)) y < dot (cis (θ x)) x := by
    simpa only [θ, dif_pos hx] using Classical.choose_spec (exists_strict_direction hS (he x hx))
  let leAngle (x y : ℂ) : Bool := decide (θ x ≤ θ y)
  let boundary := xs.mergeSort leAngle
  have hperm : boundary.Perm xs := List.mergeSort_perm _ _
  have hb (x : ℂ) (hx : x ∈ boundary) := hperm.mem_iff.mp hx
  have htrans (a b c : ℂ) (hab : leAngle a b) (hbc : leAngle b c) : leAngle a c :=
    decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc))
  have htotal (a b : ℂ) : leAngle a b || leAngle b a := by
    rcases le_total (θ a) (θ b) with hab | hba
    · simp [leAngle, hab]
    · simp [leAngle, hba]
  have hn' : boundary.Nodup := hn.perm hperm.symm
  have hsorted : boundary.Pairwise (fun x y => θ x ≤ θ y) :=
    (List.sorted_mergeSort htrans htotal xs).imp (fun h => of_decide_eq_true h)
  have hstrict : boundary.Pairwise (fun x y => θ x < θ y) := by
    apply List.Pairwise.imp_of_mem _ (hsorted.and hn')
    intro x y hx hy h
    refine lt_of_le_of_ne h.1 (fun e => ?_)
    have hx' := (hθ x (hb x hx)).2 y (he y (hb y hy)).1 h.2.symm
    have hy' := (hθ y (hb y hy)).2 x (he x (hb x hx)).1 h.2
    rw [← e] at hy'
    exact hx'.asymm hy'
  refine ⟨boundary,hperm,?_⟩
  let tagged := boundary.map (fun x => (θ x,x))
  have hm : tagged.map Prod.snd = boundary := by
    simp [tagged, List.map_map, Function.comp_def]
  rw [← hm]
  apply OrientedBoundary.of_sorted_supports (K := K) (turn := -Real.pi)
  · exact List.pairwise_map.mpr hstrict
  · simp only [tagged, List.forall_mem_map]
    intro x hx
    have hx' := (hθ x (hb x hx)).1
    exact ⟨hx'.1, by linarith only [hx'.2]⟩
  · rwa [hm]
  · simpa only [tagged, List.forall_mem_map] using (fun x hx => he x (hb x hx))
  · simp only [tagged, List.forall_mem_map]
    intro x hx y hy
    by_cases hyx : y = x
    · rw [hyx]
    · exact ((hθ x (hb x hx)).2 y hy hyx).le

/-- Reduce a nonempty finite path to a shortest extreme-vertex traversal
with a certified cyclic sequence of removals. -/
theorem exists_cyclic_shortest_extreme_traversal (xs : List ℂ) (hne : xs ≠ []) :
    ∃ (visit boundary : List ℂ),
      visit.Nodup ∧
      {y | y ∈ visit} = (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ ∧
      convexHull ℝ {y | y ∈ visit} = convexHull ℝ {x | x ∈ xs} ∧
      chainLength visit ≤ chainLength xs ∧
      OrientedBoundary boundary ∧ CyclicEndRemoval boundary visit := by
  obtain ⟨visit, hnd, he, hh, hl, hmin⟩ := exists_shortest_extreme_traversal xs
  have hne' : visit ≠ [] := by
    obtain ⟨x, ys, heq⟩ := List.exists_cons_of_ne_nil hne
    intro hnil
    have hx : x ∈ convexHull ℝ {x | x ∈ xs} := subset_convexHull ℝ _ (by simp [heq])
    rw [← hh, hnil] at hx
    simp at hx
  have hV (v : ℂ) (hv : v ∈ visit) : v ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ := by
    rw [← he]
    exact hv
  obtain ⟨boundary,hp,hccw⟩ := exists_oriented_boundary (List.finite_toSet xs) hnd hV
  exact ⟨visit, boundary, hnd, he, hh, hl, hccw,
    cyclic_endRemoval_of_shortest (convex_convexHull ℝ _) hccw hp.symm hne' hnd hV hmin⟩

end Bellman.SO2
