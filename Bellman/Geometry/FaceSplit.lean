import Bellman.Triangle.Adaptive
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Topology

open Set Bellman.SO2
noncomputable section
namespace Bellman.Geometry

private theorem dot_pair_ext {n x y : ℂ} (hn : n ≠ 0)
    (h : dot n x = dot n y)
    (ht : dot (Complex.I * n) x = dot (Complex.I * n) y) : x = y := by
  have hp : 0 < n.re^2 + n.im^2 := by
    have : 0 ≤ n.re^2 + n.im^2 := by positivity
    by_contra! hh
    have hr : n.re = 0 := by nlinarith [sq_nonneg n.im]
    have hi : n.im = 0 := by nlinarith [sq_nonneg n.re]
    apply hn
    apply Complex.ext <;> simp [hr, hi]
  simp only [dot, Complex.I_mul_re, Complex.I_mul_im] at h ht
  have hr : (n.re^2 + n.im^2) * (x.re-y.re) = 0 := by
    linear_combination n.re * h - n.im * ht
  have hi : (n.re^2 + n.im^2) * (x.im-y.im) = 0 := by
    linear_combination n.im * h + n.re * ht
  apply Complex.ext
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left (ne_of_gt hp))
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (ne_of_gt hp))



private theorem weighted_max_eq {a b H t : ℝ} (ha : a ≤ H) (hb : b ≤ H)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : (1-t)*a + t*b = H) : a = H ∧ b = H := by
  have h₁ := mul_nonneg (show 0 ≤ 1-t by linarith [ht.2]) (sub_nonneg.mpr ha)
  have h₂ := mul_nonneg (le_of_lt ht.1) (sub_nonneg.mpr hb)
  have h₃ : (1-t)*(H-a) = 0 := by nlinarith only [h₁,h₂,he]
  have h₄ : t*(H-b) = 0 := by nlinarith only [h₁,h₂,he]
  exact ⟨by have := (mul_eq_zero.mp h₃).resolve_left (by linarith [ht.2]); linarith,
    by have := (mul_eq_zero.mp h₄).resolve_left (ne_of_gt ht.1); linarith⟩

/-- A tangential maximizer on a supporting face is an extreme point.
The normal must be nonzero. -/
theorem face_tangent_max_extreme {K : Set ℂ} {n v x : ℂ} {H : ℝ}
    (hsep : ∀ y, dot n y = dot n x → dot v y = dot v x → y = x) (hx : x ∈ K) (he : dot n x = H)
    (hb : ∀ y ∈ K, dot n y ≤ H)
    (ht : ∀ y ∈ K, dot n y = H → dot v y ≤ dot v x) :
    x ∈ K.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨hx, ?_⟩
  intro y hy z hz hs
  rw [openSegment_eq_image] at hs
  obtain ⟨t, ht', he'⟩ := hs
  have hn' : (1-t)*dot n y + t*dot n z = H := by
    rw [← he, ← he']
    simp only [dot_add, dot_smul]
  obtain ⟨hy',hz'⟩ := weighted_max_eq (hb y hy) (hb z hz) ht' hn'
  have ht'' : (1-t)*dot v y + t*dot v z =
      dot v x := by
    rw [← he']
    simp only [dot_add, dot_smul]
  have hy'' := (weighted_max_eq (ht y hy hy') (ht z hz hz') ht' ht'').1
  exact hsep y (hy'.trans he.symm) hy''

private theorem continuous_dot_left_fixed (n : ℂ) : Continuous (dot n) := by
  unfold dot
  fun_prop

/-- Endpoints of a nonempty compact supporting face are extreme in the
original set. Every point of the face is between them. -/
theorem compact_face_endpoints {K : Set ℂ} {n x : ℂ} {H : ℝ}
    (hc : IsCompact K) (hn : n ≠ 0) (hx : x ∈ K) (he : dot n x = H)
    (hb : ∀ y ∈ K, dot n y ≤ H) :
    ∃ a ∈ K.extremePoints ℝ, ∃ b ∈ K.extremePoints ℝ,
      dot n a = H ∧ dot n b = H ∧ dot (Complex.I*n) a ≤ dot (Complex.I*n) b ∧
      ∃ t ∈ Icc (0:ℝ) 1, x = (1-t) • a + t • b := by
  let F : Set ℂ := K ∩ {y | dot n y = H}
  have hf : IsCompact F := hc.inter_right (isClosed_eq (continuous_dot_left_fixed n) continuous_const)
  have hxf : x ∈ F := ⟨hx,he⟩
  let v : ℂ := Complex.I*n
  obtain ⟨a,ha,ha'⟩ := hf.exists_isMinOn ⟨x,hxf⟩ (continuous_dot_left_fixed v).continuousOn
  obtain ⟨b,hb',hb''⟩ := hf.exists_isMaxOn ⟨x,hxf⟩ (continuous_dot_left_fixed v).continuousOn
  have haE : a ∈ K.extremePoints ℝ := by
    apply face_tangent_max_extreme (n := n) (v := -v) (H := H)
      (fun y hn' hv' => dot_pair_ext hn hn' (by
        change dot v y = dot v a
        simpa using hv')) ha.1 ha.2 hb
    intro y hy he'
    have hh : dot v a ≤ dot v y := ha' ⟨hy,he'⟩
    simpa using hh
  have hbE : b ∈ K.extremePoints ℝ := by
    apply face_tangent_max_extreme (n := n) (v := v) (H := H)
      (fun y hn' hv' => dot_pair_ext hn hn' hv') hb'.1 hb'.2 hb
    intro y hy he'
    exact hb'' ⟨hy,he'⟩
  refine ⟨a,haE,b,hbE,ha.2,hb'.2,?_,?_⟩
  · exact ha' hb'
  
  have hax : dot v a ≤ dot v x := ha' hxf
  have hxb : dot v x ≤ dot v b := hb'' hxf
  by_cases h : dot v a = dot v b
  · have hxa : dot v x = dot v a := by linarith
    refine ⟨0, by simp, ?_⟩
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact dot_pair_ext hn (he.trans ha.2.symm) hxa
  · have hab : 0 < dot v b - dot v a := by
      have := hax.trans hxb
      exact sub_pos.mpr (lt_of_le_of_ne this h)
    let t := (dot v x - dot v a) / (dot v b - dot v a)
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hax) hab.le,
      (div_le_one hab).mpr (by linarith)⟩
    have ht' : t * (dot v b - dot v a) = dot v x - dot v a :=
      div_mul_cancel₀ _ (ne_of_gt hab)
    refine ⟨t,ht,?_⟩
    apply dot_pair_ext hn
    · rw [dot_add, dot_smul, dot_smul, ha.2, hb'.2, he]
      ring
    · change dot v x = dot v ((1-t) • a + t • b)
      rw [dot_add, dot_smul, dot_smul]
      linarith only [ht']

/-- Split a nonnegative normal force between the two extreme endpoints of
its supporting face. Both total force and work at the marked point are preserved. -/
theorem compact_face_force_split {K : Set ℂ} {n x : ℂ} {H r : ℝ}
    (hc : IsCompact K) (hn : n ≠ 0) (hx : x ∈ K) (he : dot n x = H)
    (hb : ∀ y ∈ K, dot n y ≤ H) (hr : 0 ≤ r) :
    ∃ a ∈ K.extremePoints ℝ, ∃ b ∈ K.extremePoints ℝ,
      dot n a = H ∧ dot n b = H ∧
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v = r ∧
        u • n + v • n = r • n ∧
        dot (r • n) x = dot (u • n) a + dot (v • n) b := by
  obtain ⟨a,ha,b,hb',haH,hbH,_,t,ht,hx'⟩ :=
    compact_face_endpoints hc hn hx he hb
  refine ⟨a,ha,b,hb',haH,hbH,r*(1-t),r*t,
    mul_nonneg hr (sub_nonneg.mpr ht.2),mul_nonneg hr ht.1,?_,?_,?_⟩
  · ring
  · rw [← add_smul]
    congr 1
    ring
  · simp only [smul_dot, he, haH, hbH]
    ring

end Bellman.Geometry




