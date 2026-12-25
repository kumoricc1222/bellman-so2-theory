import Bellman.Triangle.ProfileChord
import Bellman.Triangle.JointLaw
import Bellman.Geometry.Traversal

open Set MeasureTheory Bellman.SO2 Bellman.Certification
noncomputable section
namespace Bellman.General

/-- The period representative uses the right end at a seam atom. -/
def liftAngle (c : ℝ) (v : ℂ) : ℝ :=
  toIocMod (mul_pos two_pos Real.pi_pos) c v.arg

theorem liftAngle_spec (c : ℝ) (v : ℂ) :
    liftAngle c v ∈ Ioc c (c+2*Real.pi) ∧ ‖v‖ • cis (liftAngle c v) = v := by
  let h := mul_pos two_pos Real.pi_pos
  have eq : cis (liftAngle c v) = cis v.arg := by
    conv => rhs; rw [← toIocMod_add_toIocDiv_zsmul h c v.arg]
    exact (cis_periodic.zsmul (toIocDiv h c v.arg) (liftAngle c v)).symm
  refine ⟨toIocMod_mem_Ioc h c _,?_⟩
  rw [eq, Complex.real_smul]
  exact Complex.norm_mul_exp_arg_mul_I v

theorem edge_origin {xs : List ℂ} (hn : xs.Nodup)
    (i j k : Fin xs.length)
    (det0 : (xs.get j - xs.get i).re * (xs.get k - xs.get i).im -
      (xs.get j - xs.get i).im * (xs.get k - xs.get i).re ≠ 0) :
    ∃ c : ℝ, ∀ x ∈ xs, ¬ StrictSupportOn {x | x ∈ xs} (cis c) x := by
  haveI : Nonempty (Fin xs.length) := ⟨i⟩
  obtain ⟨n,a,b,d,hu,hab,hbd,ha,_,hd⟩ := Bellman.Geometry.interleaved_of_width xs.get
    (Bellman.Geometry.width_of_det xs.get i j k det0)
  refine ⟨n.arg,?_⟩
  have ne := (List.nodup_iff_injective_get.mp hn).ne (hab.trans hbd).ne
  have maxa : SupportsOn {x | x ∈ xs} n (xs.get a) := by
    intro y hy
    obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hy
    exact ha l
  intro z hz
  exact no_strict_support_at_edge_cut (cut := n.arg) (xs.get_mem a) (xs.get_mem d) ne
    (by rw [angle_of_unit hu]; exact (ha d).antisymm (hd a))
    (by rw [angle_of_unit hu]; exact maxa) hz

namespace Forest

def ray (T : Forest) (w : ℂ × Fin 3) := T.source w.1 w.2

def load (T : Forest) (a : ℂ × Fin 3 → ℂ → ℝ) (x : ℂ) (w : ℂ × Fin 3) :=
  a w x • T.ray w

/-- The geometric chord identity holds at each prescribed non-strict seam. -/
theorem source_geometry (T : Forest) {xs : List ℂ}
    (c : ℝ) (μ : Measure ℂ) [IsFiniteMeasure μ] (hu : ∀ᵐ q ∂μ, ‖q‖ = 1)
    (a : ℂ × Fin 3 → ℂ → ℝ)
    (hi : ∀ x ∈ xs, Integrable (T.load a x) (μ.prod Measure.count))
    (hs : ∀ᵐ w ∂μ.prod (Measure.count : Measure (Fin 3)),
      (xs.map (a w)).sum = 1 ∧ ∀ x ∈ xs, a w x ≠ 0 →
        SupportsOn {z | z ∈ xs} (T.ray w) x) :
    let ν := μ.prod (Measure.count : Measure (Fin 3))
    G ν (T.load a) xs = 0 ∧
    ∀ᵐ w ∂ν, liftAngle c (T.ray w) ∈ Ioc c (c+2*Real.pi) ∧
      (xs.map (fun z => T.load a z w)).sum = T.ray w ∧
      ∀ z ∈ xs, T.load a z w ≠ 0 →
        SupportsOn {x | x ∈ xs} (cis (liftAngle c (T.ray w))) z := by
  let ν := μ.prod (Measure.count : Measure (Fin 3))
  have total : ∀ᵐ w ∂ν, (xs.map (fun z => T.load a z w)).sum = T.ray w := by
    filter_upwards [hs] with w hw
    have sum (l : List ℂ) : (l.map (fun z => T.load a z w)).sum = (l.map (a w)).sum • T.ray w := by
      induction l with
      | nil => simp
      | cons x l ih => simp only [List.map_cons,List.sum_cons,ih,add_smul]; rfl
    rw [sum,hw.1,one_smul]
  have bal : G ν (T.load a) xs = 0 := by
    rw [g_integral ν _ _ hi,integral_congr_ae total]
    have law : ν.map (fun w => (w.1,w.2)) = μ.prod Measure.count := Measure.map_id
    have h := source_law ν μ hu Prod.fst Prod.snd measurable_id law T.source (by
      intro z; fin_cases z <;> simp [source] <;> fun_prop)
    exact h.trans (by simp [T.sum_source])
  refine ⟨bal,?_⟩
  filter_upwards [total,hs] with w hw hs'
  refine ⟨(liftAngle_spec c _).1,hw,?_⟩
  intro z hz hne x hx
  have ha : a w z ≠ 0 := by intro h; exact hne (by simp [load,h])
  have hv : T.ray w ≠ 0 := by intro h; exact hne (by simp [load,h])
  have h := hs'.2 z hz ha x hx
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  rw [← smul_dot,← smul_dot,(liftAngle_spec c _).2]
  exact h

/-- The geometric chord identity holds at each prescribed non-strict seam. -/
theorem source_chord_fixed (T : Forest) {xs : List ℂ} (hne : xs ≠ []) (hn : xs.Nodup)
    (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    (c : ℝ) (hc : ∀ x ∈ xs, ¬ StrictSupportOn {x | x ∈ xs} (cis c) x)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hu : ∀ᵐ q ∂μ, ‖q‖ = 1)
    (a : ℂ × Fin 3 → ℂ → ℝ)
    (hi : ∀ x ∈ xs, Integrable (T.load a x) (μ.prod Measure.count))
    (hs : ∀ᵐ w ∂μ.prod (Measure.count : Measure (Fin 3)),
      (xs.map (a w)).sum = 1 ∧ ∀ x ∈ xs, a w x ≠ 0 →
        SupportsOn {z | z ∈ xs} (T.ray w) x) :
    ∃ boundary, boundary.Perm xs ∧ OrientedBoundary boundary ∧
    (∃ angle : ℂ → ℝ, boundary.Pairwise (fun x y => angle x < angle y) ∧
      ∀ x ∈ xs, angle x ∈ Ioo c (c+2*Real.pi) ∧
        StrictSupportOn {z | z ∈ xs} (cis (angle x)) x) ∧
    ∀ m, 0 < m → m ≤ xs.length →
      ∃ p q s d u v,
        boundary = p ++ s ∧ boundary = q ++ d ∧
        u ∈ Icc c (c+2*Real.pi) ∧ v ∈ Icc c (c+2*Real.pi) ∧
        TraceBlock boundary p q (xs.drop m) ∧
        Located {x | x ∈ xs} c p s u ∧ Located {x | x ∈ xs} c q d v ∧
        let P := profile (μ.prod Measure.count) c (liftAngle c ∘ T.ray) T.ray (T.load a)
        G (μ.prod Measure.count) (T.load a) (xs.drop m) = P q v - P p u := by
  obtain ⟨bal,src⟩ := T.source_geometry c μ hu a hi hs
  exact angular_tail_fixed _ hn he hmin hc (liftAngle c ∘ T.ray) T.ray (T.load a)
    hi src bal hne

/-- The geometric chord identity holds at each prescribed non-strict seam. -/
theorem source_chord_at (T : Forest) {xs : List ℂ} (hn : xs.Nodup)
    (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    (c : ℝ) (hc : ∀ x ∈ xs, ¬ StrictSupportOn {x | x ∈ xs} (cis c) x)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hu : ∀ᵐ q ∂μ, ‖q‖ = 1)
    (a : ℂ × Fin 3 → ℂ → ℝ)
    (hi : ∀ x ∈ xs, Integrable (T.load a x) (μ.prod Measure.count))
    (hs : ∀ᵐ w ∂μ.prod (Measure.count : Measure (Fin 3)),
      (xs.map (a w)).sum = 1 ∧ ∀ x ∈ xs, a w x ≠ 0 →
        SupportsOn {z | z ∈ xs} (T.ray w) x) :
    ∀ m, 0 < m → m ≤ xs.length →
      ∃ boundary p q s d u v, boundary.Perm xs ∧ OrientedBoundary boundary ∧
        boundary = p ++ s ∧ boundary = q ++ d ∧
        u ∈ Icc c (c+2*Real.pi) ∧ v ∈ Icc c (c+2*Real.pi) ∧
        TraceBlock boundary p q (xs.drop m) ∧
        Located {x | x ∈ xs} c p s u ∧ Located {x | x ∈ xs} c q d v ∧
        let P := profile (μ.prod Measure.count) c (liftAngle c ∘ T.ray) T.ray (T.load a)
        G (μ.prod Measure.count) (T.load a) (xs.drop m) = P q v - P p u := by
  intro m hm hm'
  have nonempty : xs ≠ [] := by intro h; simp [h] at hm'; omega
  obtain ⟨b,hb,ho,_,cuts⟩ := T.source_chord_fixed nonempty hn he hmin c hc μ hu a hi hs
  obtain ⟨p,q,s,d,u,v,rest⟩ := cuts m hm hm'
  exact ⟨b,p,q,s,d,u,v,hb,ho,rest⟩

/-- Construct the origin and both angular cuts directly from true visits.
Every side is integrated against the same rotation measure. A source
assigned to tied vertices is split before the cuts are evaluated. -/
theorem source_chord (T : Forest) {xs : List ℂ} (hn : xs.Nodup)
    (he : ∀ x ∈ xs, x ∈ (convexHull ℝ {x | x ∈ xs}).extremePoints ℝ)
    (hmin : ∀ ys, ys.Perm xs → chainLength xs ≤ chainLength ys)
    (i j k : Fin xs.length)
    (det0 : (xs.get j - xs.get i).re * (xs.get k - xs.get i).im -
      (xs.get j - xs.get i).im * (xs.get k - xs.get i).re ≠ 0)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hu : ∀ᵐ q ∂μ, ‖q‖ = 1)
    (a : ℂ × Fin 3 → ℂ → ℝ)
    (hi : ∀ x ∈ xs, Integrable (T.load a x) (μ.prod Measure.count))
    (hs : ∀ᵐ w ∂μ.prod (Measure.count : Measure (Fin 3)),
      (xs.map (a w)).sum = 1 ∧ ∀ x ∈ xs, a w x ≠ 0 →
        SupportsOn {z | z ∈ xs} (T.ray w) x) :
    ∃ c : ℝ, ∀ m, 0 < m → m ≤ xs.length →
      ∃ boundary p q s d u v, boundary.Perm xs ∧ OrientedBoundary boundary ∧
        boundary = p ++ s ∧ boundary = q ++ d ∧
        u ∈ Icc c (c+2*Real.pi) ∧ v ∈ Icc c (c+2*Real.pi) ∧
        TraceBlock boundary p q (xs.drop m) ∧
        Located {x | x ∈ xs} c p s u ∧ Located {x | x ∈ xs} c q d v ∧
        let P := profile (μ.prod Measure.count) c (liftAngle c ∘ T.ray) T.ray (T.load a)
        G (μ.prod Measure.count) (T.load a) (xs.drop m) = P q v - P p u := by
  obtain ⟨c,hc⟩ := edge_origin hn i j k det0
  exact ⟨c,T.source_chord_at hn he hmin c hc μ hu a hi hs⟩

end Forest
end Bellman.General
